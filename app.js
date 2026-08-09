const COLORS=['#32aae6','#f38020','#22a050','#8746b4'];
const SVG_NS='http://www.w3.org/2000/svg';
const $=id=>document.getElementById(id);
const cellCount=$('cellCount'),rulesInput=$('rulesInput'),treeSvg=$('treeSvg'),treeScene=$('treeScene'),analysisOutput=$('analysisOutput');
let model=null, view={scale:1,x:0,y:0}, dragging=false,last={x:0,y:0}, animationTimer=null, generatedAt=null, activeLinkHit=null;

function toast(msg){const t=$('toast');t.textContent=msg;t.classList.add('show');setTimeout(()=>t.classList.remove('show'),2200)}
function svgNode(tag,attrs={}){const n=document.createElementNS(SVG_NS,tag);Object.entries(attrs).forEach(([k,v])=>n.setAttribute(k,v));return n}
function addText(parent,x,y,text,cls){const t=svgNode('text',{x,y,class:cls});t.textContent=text;parent.appendChild(t);return t}
function parseInput(){const n=Number(cellCount.value),rules=rulesInput.value.split(/[\s,]+/).filter(Boolean).map(Number);if(!Number.isInteger(n)||n<2)throw Error('n must be an integer of 2 or more.');if(rules.length!==n)throw Error(`Please enter exactly ${n} rules.`);if(rules.some(r=>!Number.isInteger(r)||r<0||r>255))throw Error('Every rule must be an integer from 0 to 255.');if(n>16&&!confirm(`n = ${n} means ${1<<n} states and a tree with over ${(1<<(n+1)).toLocaleString()} nodes. This can take a while and may make the browser unresponsive. Continue?`))throw Error('Generation cancelled.');return{n,rules}}
function buildRmtTable(rules){const n=rules.length,t=rules.map(rule=>Array.from({length:8},(_,r)=>(rule>>r)&1));[4,5,6,7].forEach(r=>t[0][r]=2);[1,3,5,7].forEach(r=>t[n-1][r]=2);return t}
function createTree(rules,table){const n=rules.length,nodes=[{rmts:[0,1,2,3],level:0,pos:0}];for(let level=1;level<=n;level++){const start=(1<<(level-1))-1;for(let j=0;j<(1<<(level-1));j++){const parent=nodes[start+j];for(const bit of[0,1]){let child=[];for(const r of parent.rmts){if(table[level-1][r]!==bit)continue;if(level===n){child=[9];break}for(const s of[(2*r)%8,(2*r)%8+1])if(table[level][s]!==2&&!child.includes(s))child.push(s)}nodes.push({rmts:child,level,pos:2*j+bit})}}}return nodes}
const midBit=v=>(v>>1)&1;const isSelfRep=(table,l,r)=>table[l][r]!==2&&table[l][r]===midBit(r);
function computeSelfEligibility(table){const n=table.length,e=Array.from({length:n},()=>new Map());const addMark=(list,value,owner)=>{if(!list.some(m=>m.value===value&&m.owner===owner))list.push({value,owner})};for(const r of[0,1,2,3])if(isSelfRep(table,0,r)){const p=table[0][r];if(!e[0].has(p))e[0].set(p,[]);addMark(e[0].get(p),r,r)}for(let l=0;l<n-1;l++)for(const[p,marks]of e[l])for(const mark of marks){const r=mark.value;for(const s of[(2*r)%8,(2*r)%8+1])if(isSelfRep(table,l+1,s)){const cp=2*p+table[l+1][s];if(!e[l+1].has(cp))e[l+1].set(cp,[]);addMark(e[l+1].get(cp),s,mark.owner)}}return e}
function simulateForward(table){const n=table.length,count=1<<n,next=new Array(count);for(let state=0;state<count;state++){const bits=Array.from({length:n},(_,i)=>(state>>(n-1-i))&1);let val=0;for(let i=0;i<n;i++){const left=i?bits[i-1]:0,center=bits[i],right=i<n-1?bits[i+1]:0;val=val*2+table[i][left*4+center*2+right]}next[state]=val}return next}
const isReversible=f=>new Set(f).size===f.length;
function buildStd(forward){const std=new Array(forward.length).fill(0);forward.forEach((to,from)=>std[to]=from);return std}
function findCycles(std){const visited=new Array(std.length).fill(false),cycles=[];for(let start=0;start<std.length;start++){if(visited[start])continue;const path=[],pos=new Map();let cur=start;while(!visited[cur]){visited[cur]=true;pos.set(cur,path.length);path.push(cur);cur=std[cur]}if(pos.has(cur))cycles.push(path.slice(pos.get(cur)))}return cycles}
function cycleSignature(cycles){const counts=new Map();cycles.forEach(c=>counts.set(c.length,(counts.get(c.length)||0)+1));return[...counts.entries()].sort((a,b)=>a[0]-b[0]).map(([l,c])=>`${c}(${l})`).join(' ')||'None'}
function buildOwners(table){const n=table.length,out=[];let current=new Map();for(let r=0;r<=3;r++){const route=table[0][r];if(route===2)continue;if(!current.has(route))current.set(route,new Map());if(!current.get(route).has(r))current.get(route).set(r,new Set());current.get(route).get(r).add(r)}for(let l=0;l<n;l++){const nodeOwners=new Map();for(const[p,m]of current){const roots=new Set();for(const s of m.values())s.forEach(v=>roots.add(v));nodeOwners.set(p,roots)}out.push(nodeOwners);if(l===n-1)break;const next=new Map();for(const[parentPos,m]of current)for(const[r,owners]of m)for(const cr of[(2*r)%8,(2*r)%8+1]){if(table[l+1][cr]===2)continue;const cp=2*parentPos+table[l+1][cr];if(!next.has(cp))next.set(cp,new Map());if(!next.get(cp).has(cr))next.get(cp).set(cr,new Set());owners.forEach(v=>next.get(cp).get(cr).add(v))}current=next}return out}
function buildOwnerDetail(table){const n=table.length,out=[];let current=new Map();for(let r=0;r<=3;r++){const route=table[0][r];if(route===2)continue;if(!current.has(route))current.set(route,new Map());if(!current.get(route).has(r))current.get(route).set(r,new Set());current.get(route).get(r).add(r)}for(let l=0;l<n;l++){out.push(current);if(l===n-1)break;const next=new Map();for(const[parentPos,m]of current)for(const[r,owners]of m)for(const cr of[(2*r)%8,(2*r)%8+1]){if(table[l+1][cr]===2)continue;const cp=2*parentPos+table[l+1][cr];if(!next.has(cp))next.set(cp,new Map());if(!next.get(cp).has(cr))next.get(cp).set(cr,new Set());owners.forEach(v=>next.get(cp).get(cr).add(v))}current=next}return out}
function nodeRoutedRmts(level,pos){if(level<1)return[];const l=level-1,parent=model.nodes[(1<<l)-1+(pos>>1)],bit=pos&1;return parent.rmts.filter(r=>r>=0&&r<=7&&model.table[l][r]===bit)}
function nodeSelfRmts(level,pos){if(level<1)return[];const l=level-1;return(model.selfEligibility[l].get(pos)||[]).map(m=>m.value)}
function linkEndpointRmt(level,pos,preferredOwner){const routed=nodeRoutedRmts(level,pos),selfVals=nodeSelfRmts(level,pos);let remaining=routed.filter(r=>!selfVals.includes(r));if(!remaining.length)remaining=routed.slice();if(remaining.length>1){const detail=model.ownerDetail[level-1]?.get(pos);const match=remaining.find(r=>detail&&detail.get(r)&&detail.get(r).has(preferredOwner));if(match!==undefined)return match}return remaining.length?remaining[0]:preferredOwner}
function buildLinks(table,std){const n=table.length,states=std.length,levels=Array.from({length:n},()=>[]),owners=buildOwners(table);for(let l=0;l<n;l++){const count=1<<(l+1),span=states/count;for(let p=0;p<count;p++){const targets=new Set();for(let leaf=p*span;leaf<(p+1)*span;leaf++)targets.add(Math.floor(std[leaf]/span));const own=owners[l].get(p)||new Set([0]);for(const t of targets)for(const rmt of own){if(l===0&&isSelfRep(table,0,rmt))continue;levels[l].push({level:l,from:p,to:t,rmt,type:t===p?'SELF':t>p?'FORWARD':'BACKWARD'})}}}return levels}
function panBounds(){const vw=Number(treeSvg.dataset.width||1200),vh=Number(treeSvg.dataset.height||800),cw=vw*view.scale,ch=vh*view.scale;return{minX:Math.min(0,vw-cw),maxX:Math.max(0,vw-cw),minY:Math.min(0,vh-ch),maxY:Math.max(0,vh-ch)}}
function clampView(){const{minX,maxX,minY,maxY}=panBounds();view.x=Math.min(maxX,Math.max(minX,view.x));view.y=Math.min(maxY,Math.max(minY,view.y))}
function syncPanSliders(){const xs=$('panXSlider'),ys=$('panYSlider');if(!xs||!ys)return;const{minX,maxX,minY,maxY}=panBounds(),rangeX=maxX-minX,rangeY=maxY-minY;xs.disabled=rangeX<=.5;ys.disabled=rangeY<=.5;const vx=rangeX>.5?Math.round(((view.x-minX)/rangeX)*1000):500,vy=rangeY>.5?Math.round(((view.y-minY)/rangeY)*1000):500;if(document.activeElement!==xs)xs.value=String(vx);if(document.activeElement!==ys)ys.value=String(vy)}
function applyTransform(){clampView();treeScene.setAttribute('transform',`translate(${view.x} ${view.y}) scale(${view.scale})`);$('zoomValue').textContent=`${Math.round(view.scale*100)}%`;syncPanSliders()}
function resetView(){view={scale:1,x:0,y:0};applyTransform()}
function showNodeDetails(node){if(!model)return;const idx=(1<<node.level)-1+node.pos;const self=node.level? (model.selfEligibility[node.level-1]?.get(node.pos)||[]).map(m=>m.value):[];const incoming=model.links.flat().filter(l=>l.to===node.pos&&l.level+1===node.level).length;const outgoing=model.links.flat().filter(l=>l.from===node.pos&&l.level+1===node.level).length;$('nodeDetails').innerHTML=`<h3>${node.rmts[0]===9?`State E${model.n-1}.${node.pos}`:`Tree node ${node.level}.${node.pos}`}</h3><div class="detail-grid"><div class="detail-item"><span>Level</span><strong>${node.level}</strong></div><div class="detail-item"><span>Position</span><strong>${node.pos}</strong></div><div class="detail-item"><span>RMT values</span><strong>${node.rmts.length?node.rmts.join(', '):'NULL'}</strong></div><div class="detail-item"><span>Self values</span><strong>${self.length?self.join(', '):'None'}</strong></div><div class="detail-item"><span>Incoming links</span><strong>${incoming}</strong></div><div class="detail-item"><span>Outgoing links</span><strong>${outgoing}</strong></div></div><p>${node.rmts[0]===9?'This leaf represents a global state in the state transition diagram.':'This node stores the RMTs that remain reachable through its parent route.'}</p>`}
function renderTree(){const{nodes,table,links,selfEligibility,n}=model;treeScene.innerHTML='';const leafCount=1<<n,xGap=leafCount<=16?Math.max(94,1540/leafCount):Math.max(20,3200/leafCount),width=Math.max(1240,leafCount*xGap+140),yGap=150,top=70,height=(n+1)*yGap+140;treeSvg.setAttribute('viewBox',`0 0 ${width} ${height}`);treeSvg.dataset.width=width;treeSvg.dataset.height=height;const defs=svgNode('defs');COLORS.forEach((c,i)=>{const m=svgNode('marker',{id:`arrow-${i}`,markerWidth:5,markerHeight:5,refX:4.6,refY:2.5,orient:'auto'});m.appendChild(svgNode('polygon',{points:'0 0,5 2.5,0 5',fill:c}));defs.appendChild(m)});treeScene.appendChild(defs);const pos=Array.from({length:n+1},()=>[]);for(let l=0;l<=n;l++)for(let j=0;j<(1<<l);j++)pos[l][j]={x:(j+.5)*width/(1<<l),y:top+l*yGap};for(let l=0;l<n;l++){const start=(1<<l)-1;for(let j=0;j<(1<<l);j++){const parent=nodes[start+j],p=pos[l][j];for(const bit of[0,1]){const cp=2*j+bit,c=pos[l+1][cp],group=svgNode('g',{'data-level':l+1});group.appendChild(svgNode('line',{x1:p.x,y1:p.y+15,x2:c.x,y2:c.y-15,class:'edge-base'}));const routed=parent.rmts.filter(r=>r>=0&&r<=7&&table[l][r]===bit);if(routed.length)addText(group,(p.x+c.x)/2+5,(p.y+c.y)/2+12,routed.join(','),'edge-label');const selfs=[...(selfEligibility[l].get(cp)||[])].sort((a,b)=>a.value-b.value||a.owner-b.owner);selfs.forEach((mark,k)=>{const cx=(p.x+c.x)/2+(k-(selfs.length-1)/2)*15,cy=(p.y+c.y)/2-15;const selfG=svgNode('g',{class:'self-loop-hit'});selfG.appendChild(svgNode('circle',{cx,cy,r:6,class:'self-circle',stroke:COLORS[mark.owner]||'#fff'}));const t=addText(selfG,cx,cy+.5,String(mark.value),'self-text');t.setAttribute('fill',COLORS[mark.owner]||'#fff');selfG.addEventListener('mouseenter',e=>{const tt=$('tooltip');tt.style.display='block';tt.innerHTML=`<span class="tooltip-rmt" style="color:${COLORS[mark.owner]||'#fff'}">RMT ${mark.value}</span> • Self-loop at ${l+1}.${cp}`;tt.style.left=e.clientX+8+'px';tt.style.top=e.clientY+8+'px'});selfG.addEventListener('mousemove',e=>{const tt=$('tooltip');tt.style.left=e.clientX+8+'px';tt.style.top=e.clientY+8+'px'});selfG.addEventListener('mouseleave',()=>{$('tooltip').style.display='none'});group.appendChild(selfG)});treeScene.appendChild(group)}}}
for(let l=0;l<links.length;l++){
const row=l+1,seen=new Map();
// Draw lower-priority colours first and purple last. This prevents a later
// green/orange curve from visually cutting through the purple curve.
const visibleLinks=links[l].filter(link=>link.type!=='SELF').slice().sort((a,b)=>a.rmt-b.rmt);
for(const link of visibleLinks){
const from=pos[row][link.from],to=pos[row][link.to];if(!from||!to)continue;
const key=`${Math.min(link.from,link.to)}:${Math.max(link.from,link.to)}`,off=seen.get(key)||0;seen.set(key,off+1);
const dist=Math.abs(to.x-from.x);
// Give each RMT colour a small permanent lane offset as well as the normal
// duplicate-link offset, so differently coloured curves do not sit exactly
// on top of one another.
const colourLane=(link.rmt-1.5)*3;
const lift=22+Math.min(62,dist/6.2)+off*13+colourLane;
const cx=(from.x+to.x)/2+(to.x>=from.x?1:-1)*(off*5+link.rmt*.8),cy=from.y-lift;
const path=svgNode('path',{d:`M ${from.x} ${from.y-15} Q ${cx} ${cy} ${to.x} ${to.y-15}`,class:'link-curve',stroke:COLORS[link.rmt],'marker-end':`url(#arrow-${link.rmt})`,'data-level':row,'data-rmt':link.rmt});
path.style.strokeLinecap='round';
path.style.strokeLinejoin='round';
path.style.vectorEffect='non-scaling-stroke';
path.style.strokeWidth='1.25';
treeScene.appendChild(path);
const hit=svgNode('path',{d:`M ${from.x} ${from.y-15} Q ${cx} ${cy} ${to.x} ${to.y-15}`,class:'link-hit','data-level':row});
hit.style.fill='none';
hit.style.stroke='transparent';
hit.style.strokeWidth='14';
hit.style.pointerEvents='stroke';
hit.style.cursor='pointer';
const srcRmt=linkEndpointRmt(row,link.from,link.rmt),dstRmt=linkEndpointRmt(row,link.to,link.rmt);
const isLeafRow=row===n;
const rmtLabel=`RMT ${srcRmt} → Edge ${table[row-1][dstRmt]}`;
const fromLabel=isLeafRow?`E${n-1}.${link.from}`:`${row}.${link.from}`;
const toLabel=isLeafRow?`E${n-1}.${link.to}`:`${row}.${link.to}`;
const nodeLabel=isLeafRow?`${fromLabel} → ${toLabel}`:`Node ${fromLabel} → ${toLabel}`;
hit.addEventListener('mouseenter',e=>{document.querySelectorAll('#treeScene .link-curve.link-hovered').forEach(p=>{p.classList.remove('link-hovered');p.style.strokeWidth='1.25';p.style.filter=''});const tt=$('tooltip');tt.style.display='none';tt.innerHTML='';tt.style.left=e.clientX+8+'px';tt.style.top=e.clientY+8+'px';tt.style.display='block';tt.innerHTML=`<span class="tooltip-rmt">${rmtLabel}</span> • ${nodeLabel} (${link.type})`;path.classList.add('link-hovered');path.style.strokeWidth='3.2';path.style.filter=`drop-shadow(0 0 3px rgba(255,255,255,.9)) drop-shadow(0 0 9px ${COLORS[link.rmt]})`;treeScene.appendChild(path);treeScene.appendChild(hit);activeLinkHit=hit});
hit.addEventListener('mousemove',e=>{const tt=$('tooltip');tt.style.left=e.clientX+8+'px';tt.style.top=e.clientY+8+'px'});
hit.addEventListener('mouseleave',()=>{const tt=$('tooltip');tt.style.display='none';tt.innerHTML='';path.classList.remove('link-hovered');path.style.strokeWidth='1.25';path.style.filter='';if(activeLinkHit===hit)activeLinkHit=null});
treeScene.appendChild(hit);
}}
nodes.forEach(node=>{if(!node.rmts.length)return;const p=pos[node.level][node.pos],text=node.rmts[0]===9?'Leaf':node.rmts.join(' '),w=Math.max(58,text.length*7+18),g=svgNode('g',{'data-level':node.level,'data-node':`${node.level}.${node.pos}`});const rect=svgNode('rect',{x:p.x-w/2,y:p.y-14,width:w,height:28,class:node.rmts[0]===9?'node-box node-leaf':'node-box'});g.appendChild(rect);addText(g,p.x,p.y+1,text,'node-text');g.addEventListener('mouseenter',e=>{const tt=$('tooltip');tt.style.display='block';tt.textContent=`Node ${node.level}.${node.pos} · RMTs: ${node.rmts.join(', ')||'NULL'}`;showNodeDetails(node)});g.addEventListener('mousemove',e=>{const tt=$('tooltip');tt.style.left=e.clientX+14+'px';tt.style.top=e.clientY+14+'px'});g.addEventListener('mouseleave',()=>{$('tooltip').style.display='none'});g.addEventListener('click',()=>{showNodeDetails(node);document.querySelector('[data-tab="helpPanel"]').click()});treeScene.appendChild(g)});applyLevelFilter();resetView()}
function renderStd(){const svg=$('stdSvg');svg.innerHTML='';if(!model)return;const std=model.std,n=std.length,cx=300,cy=255,r=Math.min(205,120+n*5),positions=[];const defs=svgNode('defs'),m=svgNode('marker',{id:'stdArrow',markerWidth:5,markerHeight:5,refX:4.6,refY:2.5,orient:'auto'});m.appendChild(svgNode('polygon',{points:'0 0,5 2.5,0 5',fill:'#22d3ee'}));defs.appendChild(m);svg.appendChild(defs);for(let i=0;i<n;i++){const a=-Math.PI/2+i*2*Math.PI/n;positions.push({x:cx+r*Math.cos(a),y:cy+r*Math.sin(a)})}for(let i=0;i<n;i++){const a=positions[i],b=positions[std[i]],mx=(a.x+b.x)/2,my=(a.y+b.y)/2,curve=i===std[i]?`M ${a.x} ${a.y-13} C ${a.x+35} ${a.y-55},${a.x-35} ${a.y-55},${a.x} ${a.y-13}`:`M ${a.x} ${a.y} Q ${mx+12} ${my-12} ${b.x} ${b.y}`;svg.appendChild(svgNode('path',{d:curve,fill:'none',stroke:'#22d3ee','stroke-width':1.3,opacity:.55,'marker-end':'url(#stdArrow)'}))}positions.forEach((p,i)=>{svg.appendChild(svgNode('circle',{cx:p.x,cy:p.y,r:13,fill:'var(--node)',stroke:model.cycles.some(c=>c.includes(i))?'#f5c475':'#8fa7bd','stroke-width':2}));addText(svg,p.x,p.y+1,String(i),'node-text')})}
function edgeRmtPairs(n,from,to){const row=model.links[n-1];if(!row)return null;const entries=row.filter(e=>e.from===from&&e.to===to);if(!entries.length)return null;return entries.map(e=>[linkEndpointRmt(n,e.from,e.rmt),linkEndpointRmt(n,e.to,e.rmt)])}
function stdRmtLabel(n,from,to){const pairs=edgeRmtPairs(n,from,to);if(!pairs)return'';const table=model.table;return[...new Set(pairs.map(p=>`RMT ${p[0]} \u2192 Edge ${table[n-1][p[1]]}`))].join(', ')}
function analysisText(){const{rules,table,std,cycles,reversible,n}=model;let out='RMT Table:\n';rules.forEach((rule,i)=>out+=`${rule}: ${[7,6,5,4,3,2,1,0].map(r=>table[i][r]===2?'d':table[i][r]).join(' ')}\n`);if(!reversible)out+='\n*** WARNING: NOT reversible. Cycle decomposition may not represent a permutation. ***\n';out+=`\nState Transition Diagram (E${n-1}.j):\n`;std.forEach((v,j)=>{const label=stdRmtLabel(n,j,v);out+=`E${n-1}.${j} -> E${n-1}.${v}${label?` (${label})`:''}\n`});out+='\nCycles:\n';cycles.forEach(c=>{out+=c.map(v=>`E${n-1}.${v}`).join(' -> ')+` -> E${n-1}.${c[0]}\n`});out+=`\nCycle signature: ${cycleSignature(cycles)}\n`;return out}
function updateMetrics(){const flat=model.links.flat();$('statesMetric').textContent=1<<model.n;$('nodesMetric').textContent=model.nodes.length;$('selfMetric').textContent=model.selfEligibility.reduce((a,m)=>a+[...m.values()].reduce((s,v)=>s+v.length,0),0);$('forwardMetric').textContent=flat.filter(l=>l.type==='FORWARD').length;$('backwardMetric').textContent=flat.filter(l=>l.type==='BACKWARD').length;$('signatureMetric').textContent=cycleSignature(model.cycles);$('reversibleMetric').textContent=`Reversibility: ${model.reversible?'YES':'NO'}`}
function formatGeneratedDate(date){return new Intl.DateTimeFormat('en-GB',{day:'2-digit',month:'short',year:'numeric',hour:'2-digit',minute:'2-digit',hour12:false}).format(date)}
function exportBaseName(){if(!model)return'reachability-tree';const stamp=(generatedAt||new Date()).toISOString().slice(0,16).replace('T','_').replace(':','-');return`CA_${model.rules.join('_')}_n${model.n}_${stamp}`}
function updateResearchInfo(){if(!model)return;$('researchRules').textContent=model.rules.join(' ');$('researchCells').textContent=model.n;$('researchGenerated').textContent=formatGeneratedDate(generatedAt||new Date());$('researchReversible').textContent=model.reversible?'YES':'NO';$('researchSignature').textContent=cycleSignature(model.cycles);$('researchStates').textContent=1<<model.n}
function setLegendFilter(token){const isSelf=token==='self',rmt=Number(token);document.querySelectorAll('#treeScene .link-curve').forEach(path=>{const match=!isSelf&&Number(path.dataset.rmt)===rmt;path.classList.toggle('legend-muted',!match);path.classList.toggle('legend-active',match)});const activeColor=(COLORS[rmt]||'').toLowerCase();document.querySelectorAll('#treeScene .self-circle,#treeScene .self-text').forEach(el=>{if(isSelf){el.classList.remove('legend-muted');el.classList.add('legend-active');return}el.classList.remove('legend-active');const colour=(el.getAttribute('stroke')||el.getAttribute('fill')||'').toLowerCase();const keep=!!activeColor&&colour===activeColor;el.classList.toggle('legend-muted',!keep)})}
function clearLegendFilter(){document.querySelectorAll('#treeScene .legend-muted,#treeScene .legend-active').forEach(el=>el.classList.remove('legend-muted','legend-active'))}
function parseRuleSetText(text){const rules=text.split(/[\s,]+/).filter(Boolean).map(Number);if(rules.length<2)throw Error('Each rule set must contain at least 2 rules.');if(rules.some(r=>!Number.isInteger(r)||r<0||r>255))throw Error('Rules must be integers from 0 to 255.');if(rules.length>16&&!confirm(`n = ${rules.length} means ${1<<rules.length} states. This can take a while. Continue?`))throw Error('Comparison cancelled.');return rules}
function analyzeRuleSet(rules){const table=buildRmtTable(rules),forward=simulateForward(table),reversible=isReversible(forward),std=buildStd(forward),cycles=findCycles(std);return{rules,n:rules.length,reversible,std,cycles,signature:cycleSignature(cycles),states:1<<rules.length}}
function compareRuleSets(){try{const a=analyzeRuleSet(parseRuleSetText($('compareRulesA').value)),b=analyzeRuleSet(parseRuleSetText($('compareRulesB').value));const sameN=a.n===b.n,sameRules=sameN&&a.rules.every((r,i)=>r===b.rules[i]),sameSignature=a.signature===b.signature,sameStd=sameN&&a.std.length===b.std.length&&a.std.every((v,i)=>v===b.std[i]);$('comparisonResult').innerHTML=`<div class="compare-summary"><div><span>Same cell count</span><strong class="${sameN?'yes':'no'}">${sameN?'YES':'NO'}</strong></div><div><span>Same rule set</span><strong class="${sameRules?'yes':'no'}">${sameRules?'YES':'NO'}</strong></div><div><span>Same signature</span><strong class="${sameSignature?'yes':'no'}">${sameSignature?'YES':'NO'}</strong></div><div><span>Same STD</span><strong class="${sameStd?'yes':'no'}">${sameStd?'YES':'NO'}</strong></div></div><div class="compare-table"><div><b>Property</b><b>Rule Set A</b><b>Rule Set B</b></div><div><span>Rules</span><span>${a.rules.join(' ')}</span><span>${b.rules.join(' ')}</span></div><div><span>Cells</span><span>${a.n}</span><span>${b.n}</span></div><div><span>Reversible</span><span>${a.reversible?'YES':'NO'}</span><span>${b.reversible?'YES':'NO'}</span></div><div><span>Cycle signature</span><span>${a.signature}</span><span>${b.signature}</span></div><div><span>Total cycles</span><span>${a.cycles.length}</span><span>${b.cycles.length}</span></div><div><span>Total states</span><span>${a.states}</span><span>${b.states}</span></div></div>`}catch(e){toast(e.message)}}
function generate(){try{const{n,rules}=parseInput(),table=buildRmtTable(rules),nodes=createTree(rules,table),selfEligibility=computeSelfEligibility(table),forward=simulateForward(table),reversible=isReversible(forward),std=buildStd(forward),cycles=findCycles(std),links=buildLinks(table,std);model={n,rules,table,nodes,selfEligibility,forward,reversible,std,cycles,links,ownerDetail:buildOwnerDetail(table)};generatedAt=new Date();$('caTitle').textContent=`CA< ${rules.join(' ')} >    n = ${n}`;$('statusText').textContent=reversible?'Reversible cellular automata generated.':'Generated — this rule combination is not reversible.';$('levelSlider').max=n;$('levelSlider').value=n;$('levelOutput').textContent=`0–${n}`;analysisOutput.textContent=analysisText();updateMetrics();updateResearchInfo();renderTree();renderStd();toast('Analysis generated')}catch(e){toast(e.message)}}
function applyLevelFilter(){if(!model)return;const max=Number($('levelSlider').value);document.querySelectorAll('#treeScene [data-level]').forEach(n=>n.classList.toggle('level-hidden',Number(n.dataset.level)>max));$('levelOutput').textContent=`0–${max}`;$('treeHint').textContent=max===model.n?'All levels visible':`Showing through level ${max}`}
function animateTree(){if(!model)return;clearInterval(animationTimer);const max=model.n;$('levelSlider').value=0;applyLevelFilter();let l=0;$('playBtn').textContent='⏸ Playing';animationTimer=setInterval(()=>{l++;$('levelSlider').value=l;applyLevelFilter();document.querySelectorAll(`#treeScene [data-level="${l}"] .node-box,#treeScene [data-level="${l}"].node-box`).forEach(n=>n.classList.add('animate-node'));document.querySelectorAll(`#treeScene path[data-level="${l}"]`).forEach(p=>{const len=p.getTotalLength();p.style.transition='none';p.style.strokeDasharray=len;p.style.strokeDashoffset=len;p.getBoundingClientRect();p.style.transition='stroke-dashoffset .9s ease';p.style.strokeDashoffset='0'});if(l>=max){clearInterval(animationTimer);$('playBtn').textContent='▶ Animate'}},650)}
function searchNode(){if(!model)return;document.querySelectorAll('.node-box.highlight').forEach(n=>n.classList.remove('highlight'));const raw=$('nodeSearch').value.trim(),m=raw.match(/E?(\d+)[.](\d+)/i);if(!m)return toast('Use format E3.12 or 3.12');let level=Number(m[1]),pos=Number(m[2]);if(/^E/i.test(raw))level+=1;const g=document.querySelector(`[data-node="${level}.${pos}"]`);if(!g)return toast('Node not found');const rect=g.querySelector('.node-box');rect.classList.add('highlight');g.scrollIntoView({behavior:'smooth',block:'center',inline:'center'});const node=model.nodes.find(n=>n.level===level&&n.pos===pos);if(node)showNodeDetails(node);toast(`Highlighted ${raw}`)}
function serializeSvg(exportMode=true){
  const clone=treeSvg.cloneNode(true);
  clone.setAttribute('xmlns',SVG_NS);
  clone.setAttribute('width',treeSvg.dataset.width||1200);
  clone.setAttribute('height',treeSvg.dataset.height||800);
  clone.setAttribute('preserveAspectRatio','xMidYMid meet');
  clone.querySelector('#treeScene')?.setAttribute('transform','');
  const style=document.createElementNS(SVG_NS,'style');
  // Export is intentionally light and print-friendly, independent of the web theme.
  style.textContent=`
    svg{background:#ffffff}
    .node-box{fill:#f4f6f8;stroke:#b7c7d6;stroke-width:1.15;rx:0}
    .node-leaf{fill:#fffec8;stroke:#c4b93c;stroke-width:1.2}
    .node-text{fill:#202a35;font:600 12px monospace;text-anchor:middle;dominant-baseline:middle}
    .edge-base{stroke:#111827;stroke-width:1.3;opacity:.92;fill:none}
    .edge-label{fill:#8a5a00;font:700 11px monospace;paint-order:stroke;stroke:#ffffff;stroke-width:3px;stroke-linejoin:round}
    .link-curve{fill:none;stroke-width:1.25;opacity:.88;stroke-linecap:round;stroke-linejoin:round}
    .self-loop-hit{cursor:pointer}
    .self-circle{fill:#ffffff;stroke-width:2}
    .self-text{font:700 8px monospace;text-anchor:middle;dominant-baseline:middle}
    .level-hidden{display:none}
  `;
  clone.insertBefore(style,clone.firstChild);
  return new XMLSerializer().serializeToString(clone);
}
function downloadBlob(blob,name){const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)}
function exportSvg(){downloadBlob(new Blob([serializeSvg(true)],{type:'image/svg+xml'}),`${exportBaseName()}.svg`);toast('SVG exported')}

function roundedRect(ctx,x,y,w,h,r,fill,stroke){
  ctx.beginPath();ctx.roundRect(x,y,w,h,r);ctx.fillStyle=fill;ctx.fill();
  if(stroke){ctx.strokeStyle=stroke;ctx.lineWidth=1;ctx.stroke()}
}
function drawLegendItem(ctx,x,y,text,fill){
  ctx.font='bold 16px Arial';
  const w=Math.ceil(ctx.measureText(text).width)+24,h=36;
  roundedRect(ctx,x,y,w,h,0,fill,'#555');
  ctx.fillStyle='#111';ctx.fillText(text,x+12,y+24);
  return x+w+8;
}
function wrapCanvasLine(ctx,text,maxWidth){
  if(ctx.measureText(text).width<=maxWidth)return[text];
  const words=text.split(' '),lines=[];let line='';
  for(const word of words){const test=line?line+' '+word:word;if(ctx.measureText(test).width>maxWidth&&line){lines.push(line);line=word}else line=test}
  if(line)lines.push(line);return lines;
}
async function buildPrintableCanvas(){
  const svg=serializeSvg(true),blob=new Blob([svg],{type:'image/svg+xml'}),url=URL.createObjectURL(blob),img=new Image();
  await new Promise((resolve,reject)=>{img.onload=resolve;img.onerror=reject;img.src=url});

  // Java-GUI-like landscape composition. Rendered at a higher pixel density
  // (EXPORT_SCALE) and then drawn back down so exported PNG/JPEG/PDF images
  // are crisp instead of soft/blurry, especially on retina displays.
  const EXPORT_SCALE=2;
  const canvas=document.createElement('canvas');
  canvas.width=2200*EXPORT_SCALE;canvas.height=1280*EXPORT_SCALE;
  const c=canvas.getContext('2d');
  c.scale(EXPORT_SCALE,EXPORT_SCALE);
  c.fillStyle='#ffffff';c.fillRect(0,0,2200,1280);

  // Header.
  c.fillStyle='#111827';c.textAlign='center';c.font='bold 30px Arial';
  c.fillText($('caTitle').textContent,1100,46);
  c.textAlign='left';c.font='bold 18px Arial';c.fillText('Legend:',300,94);
  let lx=395,ly=67;
  lx=drawLegendItem(c,lx,ly,'0 - Sky Blue','#32aae6');
  lx=drawLegendItem(c,lx,ly,'1 - Orange','#f38020');
  lx=drawLegendItem(c,lx,ly,'2 - Green','#22a050');
  lx=drawLegendItem(c,lx,ly,'3 - Purple','#8746b4');
  lx=drawLegendItem(c,lx,ly,'Base tree - Black','#ffffff');
  drawLegendItem(c,lx,ly,'Circle = Self-loop','#ffffff');
  c.strokeStyle='#b7c1cc';c.lineWidth=1;c.beginPath();c.moveTo(0,122);c.lineTo(2200,122);c.stroke();

  // Tree is given most of the page, just as in the Java GUI.
  const leftX=10,leftY=140,leftW=1810,leftH=1115;
  const iw=Number(treeSvg.dataset.width)||1240,ih=Number(treeSvg.dataset.height)||890;
  const scale=Math.min(leftW/iw,leftH/ih);
  const drawW=iw*scale,drawH=ih*scale;
  const dx=leftX+(leftW-drawW)/2,dy=leftY+(leftH-drawH)/2;
  c.drawImage(img,dx,dy,drawW,drawH);

  // Analysis pane on the right.
  const panelX=1830,panelY=140,panelW=360,panelH=1115;
  c.fillStyle='#f6f8fa';c.fillRect(panelX,panelY,panelW,panelH);
  c.strokeStyle='#cfd8e3';c.strokeRect(panelX,panelY,panelW,panelH);
  c.fillStyle='#26323f';c.font='14px monospace';c.textAlign='left';
  let y=panelY+26;
  for(const raw of analysisOutput.textContent.split('\n')){
    const lines=wrapCanvasLine(c,raw,panelW-28);
    for(const line of lines){
      if(y>panelY+panelH-18)break;
      c.fillText(line,panelX+14,y);y+=19;
    }
    if(y>panelY+panelH-18)break;
  }
  URL.revokeObjectURL(url);
  return canvas;
}
async function exportRaster(type){
  try{
    const canvas=await buildPrintableCanvas();
    const mime=type==='png'?'image/png':'image/jpeg';
    canvas.toBlob(b=>downloadBlob(b,`${exportBaseName()}.${type}`),mime,.96);
    toast(`${type.toUpperCase()} exported`);
  }catch(e){toast('Could not export image')}
}
async function printPdf(){
  try{
    const canvas=await buildPrintableCanvas();
    const data=canvas.toDataURL('image/png');
    const w=window.open('','_blank');
    if(!w){toast('Please allow pop-ups to print PDF');return}
    w.document.write(`<!doctype html><html><head><title>${exportBaseName()}</title><style>@page{size:landscape;margin:8mm}html,body{margin:0;background:white}img{display:block;width:100%;height:auto}</style></head><body><img src="${data}"></body></html>`);
    w.document.close();
    w.onload=()=>setTimeout(()=>{w.focus();w.print()},250);
  }catch(e){toast('Could not prepare PDF')}
}

function svgUserPoint(clientX,clientY){
  const ctm=treeSvg.getScreenCTM();
  if(!ctm)return{x:clientX,y:clientY,sx:1,sy:1};
  const pt=treeSvg.createSVGPoint();pt.x=clientX;pt.y=clientY;
  const p=pt.matrixTransform(ctm.inverse());
  return{x:p.x,y:p.y,sx:ctm.a||1,sy:ctm.d||1};
}
function zoomBy(factor,clientX,clientY){
  const{x:ux,y:uy}=svgUserPoint(clientX,clientY);
  const newScale=Math.max(.1,Math.min(8,view.scale*factor));
  const lx=(ux-view.x)/view.scale,ly=(uy-view.y)/view.scale;
  view.x=ux-newScale*lx;view.y=uy-newScale*ly;view.scale=newScale;
  applyTransform();
}
$('generateBtn').onclick=generate;$('playBtn').onclick=animateTree;$('resetViewBtn').onclick=resetView;
$('fullscreenBtn').onclick=()=>{const el=$('treeViewport');if(!document.fullscreenElement){(el.requestFullscreen||el.webkitRequestFullscreen)?.call(el)}else{(document.exitFullscreen||document.webkitExitFullscreen)?.call(document)}};
document.addEventListener('fullscreenchange',()=>{const el=$('treeViewport'),active=document.fullscreenElement===el;el.classList.toggle('is-fullscreen',active);$('fullscreenBtn').textContent=active?'⛶ Exit fullscreen':'⛶ Fullscreen'});$('compareBtn').onclick=()=>{$('compareRulesA').value=rulesInput.value;$('compareModal').classList.add('show');$('compareModal').setAttribute('aria-hidden','false')};$('closeCompareBtn').onclick=()=>{$('compareModal').classList.remove('show');$('compareModal').setAttribute('aria-hidden','true')};$('runCompareBtn').onclick=compareRuleSets;$('compareModal').addEventListener('click',e=>{if(e.target===$('compareModal'))$('closeCompareBtn').click()});$('levelSlider').oninput=applyLevelFilter;$('searchBtn').onclick=searchNode;$('nodeSearch').addEventListener('keydown',e=>{if(e.key==='Enter')searchNode()});$('zoomInBtn').onclick=()=>{const r=$('treeViewport').getBoundingClientRect();zoomBy(1.15,r.left+r.width/2,r.top+r.height/2)};$('zoomOutBtn').onclick=()=>{const r=$('treeViewport').getBoundingClientRect();zoomBy(1/1.15,r.left+r.width/2,r.top+r.height/2)};$('exportMenuBtn').onclick=()=>$('exportMenu').classList.toggle('show');$('pngBtn').onclick=()=>exportRaster('png');$('jpegBtn').onclick=()=>exportRaster('jpg');$('svgBtn').onclick=exportSvg;$('pdfBtn').onclick=printPdf;$('themeBtn').onclick=()=>{const html=document.documentElement,dark=html.dataset.theme==='dark';html.dataset.theme=dark?'light':'dark';$('themeBtn').textContent=dark?'☀':'☾'};

document.querySelectorAll('.legend-filter').forEach(item=>{item.addEventListener('mouseenter',()=>setLegendFilter(item.dataset.rmt));item.addEventListener('mouseleave',clearLegendFilter);item.addEventListener('focus',()=>setLegendFilter(item.dataset.rmt));item.addEventListener('blur',clearLegendFilter)});

document.querySelectorAll('.tab').forEach(btn=>btn.onclick=()=>{document.querySelectorAll('.tab,.tab-panel').forEach(x=>x.classList.remove('active'));btn.classList.add('active');$(btn.dataset.tab).classList.add('active')});
const viewport=$('treeViewport');viewport.addEventListener('mousemove',e=>{if(!activeLinkHit)return;if(e.target===activeLinkHit)return;if(e.target.closest&&e.target.closest('.link-hit'))return;const tt=$('tooltip');tt.style.display='none';tt.innerHTML='';document.querySelectorAll('#treeScene .link-curve.link-hovered').forEach(p=>{p.classList.remove('link-hovered');p.style.strokeWidth='1.25';p.style.filter=''});activeLinkHit=null});viewport.addEventListener('mouseleave',()=>{document.querySelectorAll('#treeScene .link-curve.link-hovered').forEach(p=>{p.classList.remove('link-hovered');p.style.strokeWidth='1.25';p.style.filter=''});const tt=$('tooltip');tt.style.display='none';tt.innerHTML='';activeLinkHit=null});viewport.addEventListener('pointerdown',e=>{dragging=true;last={x:e.clientX,y:e.clientY};viewport.setPointerCapture(e.pointerId);viewport.classList.add('dragging')});viewport.addEventListener('pointermove',e=>{if(!dragging)return;const{sx,sy}=svgUserPoint(e.clientX,e.clientY);view.x+=(e.clientX-last.x)/sx;view.y+=(e.clientY-last.y)/sy;last={x:e.clientX,y:e.clientY};applyTransform()});viewport.addEventListener('pointerup',()=>{dragging=false;viewport.classList.remove('dragging')});viewport.addEventListener('wheel',e=>{e.preventDefault();zoomBy(e.deltaY<0?1.1:.9,e.clientX,e.clientY)},{passive:false});
$('panXSlider').addEventListener('input',e=>{const{minX,maxX}=panBounds();view.x=minX+(Number(e.target.value)/1000)*(maxX-minX);applyTransform()});
$('panYSlider').addEventListener('input',e=>{const{minY,maxY}=panBounds();view.y=minY+(Number(e.target.value)/1000)*(maxY-minY);applyTransform()});
cellCount.onchange=()=>{const n=Number(cellCount.value),cur=rulesInput.value.split(/[\s,]+/).filter(Boolean);if(cur.length!==n)rulesInput.value=Array.from({length:n},(_,i)=>cur[i]??'0').join(', ')};
(function particles(){const c=$('particleCanvas'),ctx=c.getContext('2d');let pts=[];function resize(){c.width=innerWidth;c.height=innerHeight;pts=Array.from({length:Math.min(70,Math.floor(innerWidth/20))},()=>({x:Math.random()*c.width,y:Math.random()*c.height,vx:(Math.random()-.5)*.25,vy:(Math.random()-.5)*.25}))}function frame(){ctx.clearRect(0,0,c.width,c.height);ctx.fillStyle='rgba(34,211,238,.28)';pts.forEach(p=>{p.x+=p.vx;p.y+=p.vy;if(p.x<0||p.x>c.width)p.vx*=-1;if(p.y<0||p.y>c.height)p.vy*=-1;ctx.beginPath();ctx.arc(p.x,p.y,1.2,0,Math.PI*2);ctx.fill()});requestAnimationFrame(frame)}addEventListener('resize',resize);resize();frame()})();
let tooltipHomeParent=null,tooltipHomeNext=null;
document.addEventListener('fullscreenchange',()=>{
  const el=$('treeViewport'),tt=$('tooltip'),active=document.fullscreenElement===el;
  if(active){
    tooltipHomeParent=tt.parentNode;tooltipHomeNext=tt.nextSibling;
    el.appendChild(tt);
  }else if(tooltipHomeParent){
    tooltipHomeParent.insertBefore(tt,tooltipHomeNext);
    tooltipHomeParent=null;tooltipHomeNext=null;
  }
});
generate();
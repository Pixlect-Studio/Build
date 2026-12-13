/* =====================================================================
   Build — js/game.js
   Needs three.js r128 and js/login.js loaded first.
   js/backend.js (module) is optional: it adds the contest and multiplayer.
   Add ?net=local to the URL to try multiplayer between tabs of one browser.
   ===================================================================== */
{
'use strict';
const $=s=>document.querySelector(s);
const el=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!=null)e.textContent=x;return e};
const clamp=(v,a,b)=>v<a?a:v>b?b:v;
const now=()=>performance.now()/1000;
// show script errors on screen, so a problem can be reported without opening the developer tools
addEventListener('error',e=>{if(!e.message||/Script error|WebGL/.test(e.message))return;let b=document.getElementById('errBox');
  if(!b){b=document.createElement('div');b.id='errBox';b.style.cssText='position:fixed;left:12px;bottom:12px;max-width:70vw;z-index:99;background:#7a1c1c;color:#fff;font:13px/1.4 monospace;padding:8px 12px;border-radius:8px;white-space:pre-wrap';document.body.append(b)}
  b.textContent='Build hit an error: '+e.message+(e.lineno?' (game.js line '+e.lineno+')':'')});
const str=(v,n)=>typeof v==='string'?v.slice(0,n):'';

/* ============================ settings ============================ */
const DEF={physics:true,water:true,pixels:true,pixelSize:32,pixelAmount:1,rubble:true,mobs:true,shake:true,bob:true,hand:true,fov:75,sens:1,invert:false,autojump:false,
  volume:.8,shadows:true,weather:true,daycycle:true,time:.3,name:'',mods:{},worldSize:128,rt:0,voices:true,resScale:1,fog:1,clouds:true,bright:1,pack:'default',modsWiped:false};
const S={...DEF};
try{const s=JSON.parse(localStorage.getItem('build:settings')||'{}');for(const k in DEF)if(typeof s[k]===typeof DEF[k])S[k]=s[k]}catch(e){}
// every mod starts switched off (one-time reset of saved mod prefs too)
if(!S.modsWiped){S.mods={};S.modsWiped=true;saveS()}
if(!S.name)S.name='Builder'+(1000+Math.floor(Math.random()*9000));
function saveS(){try{localStorage.setItem('build:settings',JSON.stringify(S))}catch(e){}}

/* ============================ shared state ============================ */
let mode='title',inGame=false,screen='title';
let room=null,visiting=null,home=null;
let cur=null,undo=[],lastBoomAct=null,lastBoomT=0,blasted=0,brush=0,placeMode=0,view=0;
const outSets=new Map();let outFx=[];
const remotes=new Map();

/* ============================ 64px texture atlas ============================ */
const TS=64,COLS=16,ROWS=16,AW=TS*COLS,AH=TS*ROWS;
const atlas=document.createElement('canvas');atlas.width=AW;atlas.height=AH;
const actx=atlas.getContext('2d',{willReadFrequently:true});
let seed=7;const rnd=()=>(seed=(seed*16807)%2147483647)/2147483647;
const cl=v=>v<0?0:v>255?255:v|0;
function hash(x,z){let h=(Math.imul(x|0,374761393)+Math.imul(z|0,668265263)+1337)|0;h=Math.imul(h^(h>>>13),1274126177);return ((h^(h>>>16))>>>0)/4294967296}
function vnoise(x,z){const xi=Math.floor(x),zi=Math.floor(z),s=t=>t*t*(3-2*t),u=s(x-xi),v=s(z-zi);
  const a=hash(xi,zi),b=hash(xi+1,zi),c=hash(xi,zi+1),d=hash(xi+1,zi+1);return a+(b-a)*u+(c-a)*v+(a-b-c+d)*u*v}
// tileable value noise: u,v in 0..16, f*16 must be a whole number
function tn(u,v,f,k=0){const P=Math.round(16*f),x=u*f,z=v*f,xi=Math.floor(x),zi=Math.floor(z),s=t=>t*t*(3-2*t),a1=s(x-xi),b1=s(z-zi);
  const Hh=(i,j)=>hash(((i%P)+P)%P+k*1013,((j%P)+P)%P-k*733);const a=Hh(xi,zi),b=Hh(xi+1,zi),c=Hh(xi,zi+1),d=Hh(xi+1,zi+1);
  return a+(b-a)*a1+(c-a)*b1+(a-b-c+d)*a1*b1}
// tileable voronoi: returns [nearest distance, second distance, cell id]
function vor(u,v,cells,k){const cs=16/cells,gx=Math.floor(u/cs),gy=Math.floor(v/cs);let d1=1e9,d2=1e9,id=0;
  for(let j=-1;j<=1;j++)for(let i=-1;i<=1;i++){const cx=gx+i,cy=gy+j,wx=((cx%cells)+cells)%cells,wy=((cy%cells)+cells)%cells;
    const px=(cx+.15+hash(wx+k,wy)*.7)*cs,py=(cy+.15+hash(wx,wy+k*7)*.7)*cs,d=Math.hypot(u-px,v-py);
    if(d<d1){d2=d1;d1=d;id=wx+wy*cells}else if(d<d2)d2=d}return [d1,d2,id]}
const mixc=(a,b,t)=>[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,a[2]+(b[2]-a[2])*t];
const mul=(c,k)=>[c[0]*k,c[1]*k,c[2]*k];
const nz=(c,v)=>{const k=(rnd()-.5)*2*v;return [c[0]+k,c[1]+k,c[2]+k,c[3]]};
let tileCount=0;const tileAvg=[];
function tile(fn,bev=0){const i=tileCount++,img=actx.createImageData(TS,TS),d=img.data;let r=0,g=0,b=0;
  for(let Y=0;Y<TS;Y++)for(let X=0;X<TS;X++){const c=fn(X/4+.125,Y/4+.125,X,Y);let k=1;
    if(bev){if(X<2||Y<2)k=1+bev;else if(X>61||Y>61)k=1-bev}
    const o=(Y*TS+X)*4;d[o]=cl(c[0]*k);d[o+1]=cl(c[1]*k);d[o+2]=cl(c[2]*k);d[o+3]=c[3]===undefined?255:c[3];r+=d[o];g+=d[o+1];b+=d[o+2]}
  actx.putImageData(img,(i%COLS)*TS,(i/COLS|0)*TS);tileAvg[i]=[r/4096/255,g/4096/255,b/4096/255];return i}
const T={};
const GR=[[74,146,50],[112,186,70]],DI=[[116,82,56],[150,108,74]];
T.grassTop=tile((u,v)=>{let c=mixc(GR[0],GR[1],tn(u,v,.5));const r=rnd();if(r<.08)c=mul(c,1.18);else if(r<.13)c=mul(c,.78);return nz(c,8)});
T.dirt=tile((u,v)=>{if(tn(u,v,1,3)>.78)return nz([104,96,90],10);return nz(mixc(DI[0],DI[1],tn(u,v,.5,1)),9)});
T.grassSide=tile((u,v)=>{const h=2.2+tn(u,0,1,5)*2.4+(hash(Math.floor(u*2),3)<.25?1.3:0);
  if(v<h)return nz(mul(mixc(GR[0],GR[1],tn(u,v,.5)),1-v/h*.18),8);return nz(mixc(DI[0],DI[1],tn(u,v,.5,1)),9)});
T.stone=tile((u,v)=>{let c=mixc([108,108,114],[146,146,152],tn(u,v,.25,2));if(Math.abs(tn(u,v,.25,7)-.5)<.022)c=mul(c,.62);return nz(c,7)});
T.cobble=tile((u,v)=>{const [d1,d2,id]=vor(u,v,4,3);if(d2-d1<.32)return nz([66,66,72],5);
  let c=mul([140,140,146],.78+hash(id,9)*.36);c=mul(c,1.1-d1*.09);if(d2-d1<.7)c=mul(c,.88);return nz(c,8)});
T.sand=tile((u,v)=>{let c=mixc([212,192,136],[234,218,166],tn(u,v,.5,4));if(rnd()<.04)c=mul(c,.86);return nz(c,6)});
T.logSide=tile((u,v)=>{const g=Math.sin(u*1.55+tn(u,v,.25,6)*5);if(g>.65)return nz([70,50,30],5);return nz(mixc([100,72,44],[126,94,58],tn(u,v,1,8)),6)},.06);
T.logTop=tile((u,v)=>{const dx=u-8,dy=v-8;if(Math.max(Math.abs(dx),Math.abs(dy))>7.1)return nz([88,64,38],6);
  const d=Math.hypot(dx,dy)+tn(u,v,.5,9)*.9;return nz(Math.sin(d*2.4)>.3?[156,116,70]:[198,158,102],5)});
T.planks=tile((u,v)=>{const board=Math.floor(v/4),off=(board*5+3)%16;if(v%4<.3||Math.abs(u-off)<.18)return nz([92,64,38],4);
  const g=Math.sin((u+board*13)*.8+tn(u,v,.25,board+2)*6);let c=mixc([168,126,76],[198,154,98],g*.5+.5);
  if(v%4>3.55)c=mul(c,.86);if(v%4<.75)c=mul(c,1.07);return nz(c,5)});
T.leaves=tile((u,v)=>{const n=tn(u,v,1,11);let c=n>.62?[98,172,72]:n<.3?[36,84,32]:[62,132,50];if(rnd()<.06)c=[28,62,24];return nz(c,9)});
T.glass=tile((u,v,X,Y)=>{if(X<3||Y<3||X>60||Y>60)return [214,236,250,255];if(X<5||Y<5||X>58||Y>58)return [168,204,228,255];
  const d=u-v;if((d>3&&d<3.6&&u>5&&u<13)||(d>5.2&&d<5.5&&u>7&&u<14))return [255,255,255,190];return [176,218,245,40]});
T.brick=tile((u,v)=>{const row=Math.floor(v/4),off=(row%2)*4,fu=(u+off)%8,fv=v%4;if(fv<.42||fu<.42)return nz([196,186,170],6);
  let c=mul([166,62,46],.84+hash(Math.floor((u+off)/8),row)*.3);if(fv<.9)c=mul(c,1.12);if(fv>3.5||fu>7.55)c=mul(c,.82);return nz(c,9)});
const CONC=[['White',[232,234,236]],['Red',[196,42,38]],['Orange',[234,126,30]],['Yellow',[244,204,50]],['Lime',[118,198,58]],['Blue',[42,88,198]],['Purple',[128,58,188]],['Black',[28,28,34]]];
const concTiles=CONC.map((c,i)=>tile((u,v)=>nz(mul(c[1],.96+tn(u,v,.25,20+i)*.08),3),.07));
T.gold=tile((u,v)=>{const fu=u%8,fv=v%8;if(fu<.5||fv<.5)return nz([255,236,140],4);if(fu>7.5||fv>7.5)return nz([170,124,22],4);
  if((u+v)%16<1.3)return [255,248,196];return nz([242,196,54],6)});
T.lamp=tile((u,v,X,Y)=>{if(X<6||Y<6||X>57||Y>57)return nz([86,66,40],5);if(Math.abs(u-8)<.35||Math.abs(v-8)<.35)return [255,246,214];
  return nz(mixc([255,212,104],[255,240,170],1-Math.hypot(u-8,v-8)/11),4)});
T.obsidian=tile((u,v)=>{if(rnd()<.018)return [156,104,214];return nz(mixc([20,12,32],[46,28,66],tn(u,v,.5,12)),4)});
T.bedrock=tile((u,v)=>{const n=tn(u,v,1,13);return nz(n>.55?[118,118,120]:mixc([40,40,42],[84,84,88],n*1.6),12)});
function tntSet(c,band,top){const dark=mul(c,.6);
  return [
    tile((u,v,X,Y)=>{if(X<3||Y<3||X>60||Y>60)return nz(dark,5);if(top){const t=top(u,v);if(t)return t}
      const d=Math.hypot(u-8,v-8);if(d<1.2)return [240,240,240];if(d<3)return nz([36,32,32],4);if(v%4<.3)return nz(dark,4);return nz(c,8)}),
    tile((u,v)=>{if((v>4.6&&v<5)||(v>11&&v<11.4))return [20,20,20];if(v>=5&&v<=11)return (Math.floor((u+v)*.5)%2)?band:[28,28,28];
      if(u%4<.3)return nz(dark,5);return nz(c,9)},.05),
    tile(()=>nz(dark,8))]}
const tntT=tntSet([204,42,36],[246,204,40]),megaT=tntSet([122,44,176],[246,204,40]),clusT=tntSet([40,150,72],[246,204,40]);
const nukeT=tntSet([226,226,218],[246,204,40],(u,v)=>{const d=Math.hypot(u-8,v-8),a=Math.atan2(v-8,u-8)+Math.PI;
  if(d<1.1)return [30,30,30];if(d>1.6&&d<5.2&&Math.floor(a/(Math.PI/3))%2===0)return [30,30,30];if(d<5.6)return [246,204,40];return null});
const drillT=tntSet([60,104,170],[220,220,228],(u,v)=>{const d=Math.hypot(u-8,v-8),a=Math.atan2(v-8,u-8);
  if(d<5&&Math.sin(a*3+d*1.6)>0)return [200,204,214];if(d<5.4)return [90,94,104];return null});
T.snow=tile((u,v)=>{if(rnd()<.01)return [255,255,255];return nz(mixc([222,232,244],[250,252,255],tn(u,v,.5,14)),4)});
T.ice=tile((u,v)=>{if(Math.abs(tn(u,v,.5,15)-.5)<.02)return [232,246,255,235];const c=mixc([142,190,234],[184,218,248],tn(u,v,.25,16));return [...nz(c,4).slice(0,3),190]});
T.quartz=tile((u,v)=>{if(Math.abs(tn(u,v,.25,17)-.5)<.014)return nz([206,196,192],3);return nz([234,228,220],3)},.1);
T.stoneBrick=tile((u,v)=>{const row=Math.floor(v/8),off=(row%2)*4,fu=(u+off)%8,fv=v%8;if(fv<.45||fu<.45)return nz([82,82,88],4);
  let c=mul([136,136,142],.9+hash(Math.floor((u+off)/8),row)*.18);if(fv<1)c=mul(c,1.1);if(fv>7.3||fu>7.4)c=mul(c,.8);
  if(Math.abs(tn(u,v,.5,18)-.5)<.02)c=mul(c,.7);return nz(c,6)});
T.mossy=tile((u,v)=>{const [d1,d2,id]=vor(u,v,4,3);if(d2-d1<.32)return nz([58,70,52],5);let c=mul([136,138,140],.8+hash(id,9)*.3);
  if(tn(u,v,.5,19)>.52)c=mixc(c,[70,132,52],.8);return nz(mul(c,1.08-d1*.08),8)});
T.copper=tile((u,v)=>{if(u%8<.3||v%8<.3)return nz([150,80,50],4);let c=mixc([190,104,66],[220,132,86],tn(u,v,.5,21));
  if(tn(u,v,.5,22)>.64)c=[86,170,138];return nz(c,6)});
T.basalt=tile((u,v)=>{const col=Math.floor(u/4);if(u%4<.35)return nz([30,30,36],4);if(Math.abs(v-hash(col,5)*16)<.22)return [28,28,34];
  return nz(mul([72,72,80],.85+hash(col,1)*.3),7)});
T.terracotta=tile((u,v)=>nz(mul([170,96,64],1+Math.sin(v*1.4)*.035+tn(u,v,.25,23)*.05),5),.05);
T.lighter=tile((u,v)=>{if(v>=11&&u>=5&&u<=11)return (u<5.5||u>10.5||v>15.5)?[70,70,80]:[150,155,170];
  const e=(u-8)*(u-8)/12+(v-6)*(v-6)/26;if(e<1)return e<.35?[255,246,170]:e<.7?[255,190,50]:[235,90,30];return [0,0,0,0]});
T.launcher=tile((u,v)=>{const a=(u+v-16)/1.414,b=(u-v)/1.414;if(Math.abs(b)<2.2&&a>-9&&a<7)return Math.abs(b)<.6?[214,44,40]:nz([110,116,128],8);
  if(Math.abs(b)<3&&a>=7&&a<8.5)return [60,60,68];if(a<-4&&b>1&&b<4&&a>-7)return [70,52,36];return [0,0,0,0]});
T.gravel=tile((u,v)=>{const [d1,d2,id]=vor(u,v,8,31);if(d2-d1<.16)return nz([88,82,80],6);
  const c=[[132,124,120],[150,140,134],[112,106,104],[168,156,146]][Math.floor(hash(id,4)*4)];return nz(mul(c,1.08-d1*.12),8)});
const holeT=tntSet([34,22,58],[150,90,255],(u,v)=>{const d=Math.hypot(u-8,v-8),a=Math.atan2(v-8,u-8);
  if(d<1.6)return [0,0,0];if(d<6&&Math.sin(a*2+d*1.3)>.2)return [150+d*12,90,255];if(d<6.4)return [20,12,34];return null});
// underworld, water and desert tiles
T.ash=tile((u,v)=>{const [d1,d2,id]=vor(u,v,5,41);if(d2-d1<.22)return nz([150,152,166],5);let c=mixc([206,208,220],[236,238,246],hash(id,3));// the Rift's pale stone
  if(tn(u,v,.5,42)>.62)c=mul(c,.82);return nz(mul(c,1.06-d1*.07),8)});
T.magma=tile((u,v)=>{const [d1,d2]=vor(u,v,4,43);if(d2-d1<.3)return nz([70,22,12],6);return nz(mixc([255,104,18],[255,206,70],clamp(tn(u,v,.5,44)*1.3-d1*.25,0,1)),10)});
T.ember=tile((u,v)=>{const a=Math.abs(((u+v*.5)%5.3)-2.6),b=Math.abs(((u*.6-v)%4.1+4.1)%4.1-2);if(a<.35||b<.3)return [255,236,190];
  return nz(mixc([226,58,74],[255,168,96],tn(u,v,.5,45)),9)});
T.bone=tile((u,v)=>{if(u%4<.3)return nz([196,186,160],4);return nz(mixc([226,220,198],[242,238,222],tn(u,v,.25,46)),5)},.06);
T.cap=tile((u,v)=>{const [d1]=vor(u,v,3,47);if(d1<.55)return nz([246,226,200],6);return nz(mixc([150,22,36],[196,44,52],tn(u,v,.5,48)),8)});
T.rift=tile((u,v)=>{const dx=u-8,dy=v-8,r=Math.hypot(dx,dy),a=Math.atan2(dy,dx),s=Math.sin(a*3+r*1.1);
  const c=mixc([196,204,222],[255,255,255],s*.5+.5);return [...nz(c,6).slice(0,3),s>.75?235:190]});
T.water=tile((u,v)=>{const w=tn(u,v,.5,49);const c=mixc([34,92,190],[72,140,226],w);if(Math.abs(tn(u,v,.25,50)-.5)<.03)return [150,200,250,190];return [...nz(c,4).slice(0,3),165]});
T.cactusSide=tile((u,v)=>{const f=u%4;if(f<.4)return nz([30,92,40],5);if(f>1.8&&f<2.2&&(v*2|0)%3===0)return [236,232,190];return nz(mixc([56,140,62],[78,168,78],tn(u,v,.5,51)),6)});
T.cactusTop=tile((u,v)=>{const d=Math.max(Math.abs(u-8),Math.abs(v-8));if(d>7.4)return nz([30,92,40],4);if(d%3<.4)return nz([46,120,54],4);return nz([70,160,74],6)});
// furniture: doors, beds, bookshelves and cabinets
const WOODL=[176,132,82],WOODD=[92,62,36],woodBoards=(u,v,k)=>{if(u%4<.3)return nz(mul(WOODL,.72),4);return nz(mixc(WOODL,[200,156,100],tn(u,v,.25,k)),5)};
T.doorLow=tile((u,v)=>{if(u<1.2||u>14.8||v>14.8)return nz(WOODD,4);if(Math.hypot(u-12.6,v-3)<.85)return [236,200,84];
  if(u>2.6&&u<13.4&&v>5&&v<13.4&&(u<3.2||u>12.8||v<5.6||v>12.8))return nz(mul(WOODD,1.2),4);return woodBoards(u,v,61)});
T.doorHigh=tile((u,v)=>{if(u<1.2||u>14.8||v<1.2)return nz(WOODD,4);if(u>2.6&&u<13.4&&v>2.6&&v<11){if(Math.abs(u-8)<.5||Math.abs(v-6.8)<.5)return nz(WOODD,4);
    return (u-v)%5<1.1&&(u-v)%5>.4?[226,242,252]:[164,206,232]}return woodBoards(u,v,62)});
T.bedTop=tile((u,v)=>{if(v<4.6){if(u<1||u>15||v<1)return nz([206,206,212],3);return nz([240,240,244],3)}
  if(v<5.4)return nz([236,236,240],3);const c=[184,38,44];return nz(Math.abs((u+v)%6-3)<.4?mul(c,1.12):c,6)});
T.bedSide=tile((u,v)=>v<9.6?nz([184,38,44],6):v<10.3?nz([236,236,240],3):woodBoards(v,u,63));
T.shelf=tile((u,v)=>{if(u<1.2||u>14.8||v<1.2||v>14.8||(v>7.4&&v<8.6))return woodBoards(v,u,64);const row=v<8?0:1,b=Math.floor((u-1.2)/1.7),
    BK=[[150,40,40],[44,84,150],[52,120,60],[200,160,60],[110,60,140],[180,110,60],[60,60,66]],c=BK[(hash(b,row*7+3)*BK.length)|0],top=(row?8.6:1.2)+hash(b,row+11)*2.4;
  if(v<top)return nz([58,40,24],3);if((u-1.2)%1.7<.25)return nz(mul(c,.6),3);if(Math.abs(v-(top+(row?5.5:5.4)*.45))<.3)return [228,212,150];return nz(c,6)});
T.cabinet=tile((u,v)=>{if(u<1.2||u>14.8||v<1.2||v>14.8||Math.abs(v-8)<.5)return nz(WOODD,4);if(Math.hypot(u-8,v-4.6)<.7||Math.hypot(u-8,v-11.4)<.7)return [236,200,84];
  if(Math.abs(v-4.6)<.25&&Math.abs(u-8)<3.2||Math.abs(v-11.4)<.25&&Math.abs(u-8)<3.2)return nz(WOODD,4);return woodBoards(v,u,65)});
// swords (stone, iron, diamond) and armour (iron, gold, diamond × helmet, chestplate, leggings, boots)
const swordTile=(blade,guard)=>tile((u,v)=>{const a=(u-v)/1.414,b=(u+v-16)/1.414,ab=Math.abs(b);
  if(a>=-3&&a<9&&ab<1.15)return ab<.45?mul(blade,1.18):b>0?mul(blade,.78):blade;if(a>=9&&a<10.6&&ab<1.15-(a-9)*.7)return mul(blade,1.1);
  if(a>=-4.2&&a<-3&&ab<3)return ab>2.4?mul(guard,.7):guard;if(a>=-8&&a<-4.2&&ab<.65)return ab<.3?[120,84,52]:[86,58,34];if(a>=-9.2&&a<-8&&ab<1)return guard;return [0,0,0,0]});
T.swords=[swordTile([150,150,156],[110,80,50]),swordTile([226,228,234],[96,96,104]),swordTile([96,228,222],[226,184,60])];
const ARM_SHAPES=[(u,v)=>v>=4&&v<12&&u>=3&&u<13&&!(v>=8&&u>=5&&u<11)&&!((u<4||u>=12)&&v<5),
  (u,v)=>(v>=3&&v<6&&u>=2&&u<14&&!(u>=6.5&&u<9.5&&v<5))||(v>=6&&v<14&&u>=4&&u<12),
  (u,v)=>(v>=3&&v<5.5&&u>=4&&u<12)||(v>=5.5&&v<14&&((u>=4&&u<7.6)||(u>=8.4&&u<12))),
  (u,v)=>(v>=7&&v<13&&((u>=3&&u<6.6)||(u>=9.4&&u<13)))||(v>=11&&v<13&&((u>=2&&u<3)||(u>=13&&u<14)))];
T.armor=[];for(const c of [[206,208,216],[242,196,58],[92,224,218]])for(let k=0;k<4;k++){const f=ARM_SHAPES[k];
  T.armor.push(tile((u,v)=>{if(!f(u,v))return [0,0,0,0];const e=!f(u-.6,v)||!f(u+.6,v)||!f(u,v-.6)||!f(u,v+.6);return e?mul(c,.55):nz(mul(c,1.05-v*.02),4)}))}
T.frame=tile((u,v)=>{const d=Math.min(u,v,16-u,16-v);if(d<2)return [0,0,0,0];if(d<3.4)return nz(mixc([150,104,60],[120,82,46],(u+v)%2>1?1:0),5);return nz([132,96,64],5)});
// Furniture Mod and new blocks
T.fabric=tile((u,v)=>{if(u%8<.35||v%8<.35)return nz([58,84,128],3);const w=(Math.floor(u*2)+Math.floor(v*2))%2;return nz(w?[78,108,156]:[72,100,148],4)},.05);
T.screen=tile((u,v,X,Y)=>{if(X<4||Y<4||X>59||Y>59)return nz([24,24,28],3);const d=u-v*.6;if(d>2&&d<4.5)return [70,90,130];return nz(mixc([18,30,64],[30,52,110],v/16),3)});
T.darkMetal=tile((u,v)=>nz(mixc([36,36,42],[54,54,62],tn(u,v,.5,71)),4),.06);
T.fridge=tile((u,v,X,Y)=>{if(X<2||Y<2||X>61||Y>61)return nz([190,196,204],3);if(Math.abs(v-6)<.25)return [150,156,166];if(u>12.4&&u<13.3&&(v<5||v>7&&v<12))return [160,166,176];return nz([236,240,244],3)});
T.stoveTop=tile((u,v)=>{for(const [a,b] of [[4.5,4.5],[11.5,4.5],[4.5,11.5],[11.5,11.5]]){const d=Math.hypot(u-a,v-b);if(d<3&&d>2.2||d<1)return [90,90,96];if(d<3)return [30,30,34]}return nz([46,46,52],3)});
T.stoveSide=tile((u,v,X,Y)=>{if(v<3)return nz([60,60,66],3);if(u>3&&u<13&&v>5.5&&v<13){if(u<3.6||u>12.4||v<6.1||v>12.4)return [120,120,128];return nz([28,26,30],3)}return nz([228,230,234],3)});
T.marble=tile((u,v)=>{const n=Math.abs(tn(u,v,.25,72)-.5);if(n<.03)return nz([150,150,160],3);return nz(mixc([226,226,230],[246,246,250],tn(u,v,.5,73)),3)},.05);
T.rug=tile((u,v)=>{const d=Math.min(u,v,16-u,16-v);if(d<1)return nz([120,30,30],3);if(d<2)return nz([220,176,70],3);const a=Math.abs(u-8)+Math.abs(v-8);
  if(Math.abs(a-4)<.6||Math.abs(a-1.5)<.5)return nz([230,190,90],3);return nz([170,40,44],4)});
T.shade=tile((u,v)=>nz(mixc([255,236,190],[255,214,140],v/16),4));
T.sandTop=tile((u,v)=>nz(mixc([216,196,140],[232,214,160],tn(u,v,.5,74)),4),.08);
T.sandSide=tile((u,v)=>{const b=v%5;if(b<.4)return nz([180,158,104],3);return nz(mixc([214,192,136],[230,210,156],tn(u,v,.25,75)),4)});
T.hayTop=tile((u,v)=>{const d=Math.hypot(u-8,v-8);if(Math.sin(d*2.2)>.6)return nz([170,140,40],5);return nz([214,186,70],6)});
T.haySide=tile((u,v)=>{if(v>4&&v<5||v>11&&v<12)return nz([120,70,30],3);const s=Math.sin(u*3+tn(u,v,1,76)*4);return nz(s>.5?[196,164,52]:[222,194,80],6)});
T.pumpkinTop=tile((u,v)=>{if(Math.hypot(u-8,v-8)<1.4)return nz([90,110,40],3);return nz([220,130,30],5)});
T.pumpkinSide=tile((u,v)=>{const r=u%4;if(r<.5)return nz([170,90,20],4);return nz(mixc([226,136,30],[240,156,48],Math.sin(r/4*Math.PI)),5)});
T.jackFace=tile((u,v)=>{const r=u%4,base=r<.5?[170,90,20]:[230,140,34];const eye=(Math.abs(u-5)+Math.abs(v-6)<1.6)||(Math.abs(u-11)+Math.abs(v-6)<1.6);
  const mouth=v>9.5&&v<12&&u>3.5&&u<12.5&&!((v<10.5)&&(Math.floor(u)%3===0));if(eye||mouth)return [255,226,120];return nz(base,5)});
T.lantern=tile((u,v)=>{if(u%5<.6||v<1.5||v>14.5)return nz([60,60,66],3);return nz(mixc([255,200,90],[255,236,170],1-Math.abs(u-8)/8),4)});
T.stem=tile((u,v)=>nz([66,150,52],6));
T.petalR=tile((u,v)=>Math.hypot(u-8,v-8)<2?[250,210,60]:nz([214,40,52],6));
T.petalY=tile((u,v)=>Math.hypot(u-8,v-8)<2?[150,96,30]:nz([250,214,52],6));
// birch: white bark with dark scars, paler leaves
T.birchSide=tile((u,v)=>{const scar=tn(u,v,.25,13)>.68&&hash(Math.floor(v*1.5),31)<.45;if(scar)return nz([46,44,40],5);
  return nz(mixc([214,210,198],[236,234,226],tn(u,v,.5,14)),5)},.05);
T.birchTop=tile((u,v)=>{const dx=u-8,dy=v-8;if(Math.max(Math.abs(dx),Math.abs(dy))>7.1)return nz([222,218,206],5);
  const d=Math.hypot(dx,dy)+tn(u,v,.5,15)*.9;return nz(Math.sin(d*2.4)>.3?[196,176,128]:[226,206,152],5)});
T.birchLeaves=tile((u,v)=>{const n=tn(u,v,1,16);let c=n>.62?[150,196,86]:n<.3?[72,120,44]:[112,164,66];if(rnd()<.06)c=[56,96,36];return nz(c,9)});
// cherry blossom, glowstone, mud bricks, prismarine, moss
T.cherrySide=tile((u,v)=>{const g=Math.sin(u*1.4+tn(u,v,.25,17)*5);if(g>.7)return nz([58,30,34],5);return nz(mixc([92,48,52],[118,64,66],tn(u,v,1,18)),6)},.06);
T.cherryLeaves=tile((u,v)=>{const n=tn(u,v,1,19);let c=n>.62?[252,196,222]:n<.3?[206,118,160]:[236,160,196];if(rnd()<.06)c=[255,236,246];return nz(c,8)});
T.glowstone=tile((u,v)=>{const [d1,d2,id]=vor(u,v,5,21);if(d2-d1<.25)return nz([150,104,40],6);return nz(mul([252,214,120],.82+hash(id,4)*.3),10)});
T.mudBrick=tile((u,v)=>{const row=Math.floor(v/4),off=row%2?4:0;if(v%4<.35||((u+off)%8)<.35)return nz([96,74,58],4);return nz(mixc([140,110,84],[160,128,98],tn(u,v,.5,22)),6)});
T.prismarine=tile((u,v)=>{let c=mixc([72,150,140],[110,184,170],tn(u,v,.5,23));if(Math.abs(tn(u,v,.25,24)-.5)<.03)c=mul(c,.6);return nz(c,7)});
T.moss=tile((u,v)=>{const n=tn(u,v,1,25);return nz(n>.6?[104,150,52]:n<.32?[60,98,34]:[82,124,42],9)});
const freezeT=tntSet([96,176,232],[236,246,255],(u,v)=>{const d=Math.hypot(u-8,v-8),a=Math.atan2(v-8,u-8);if(d<5.2&&Math.abs(Math.sin(a*3))<.16)return [240,250,255];return null});
const lavaT=tntSet([226,104,24],[60,30,20],(u,v)=>{const d=Math.hypot(u-8,v-8);if(d<5&&tn(u,v,1,26)>.45)return [255,200,60];return null});
const forestT=tntSet([74,140,52],[122,84,46],(u,v)=>{const d=Math.hypot(u-8,v-8);if(d<4.6)return d<1.4?[120,84,46]:[54,120,40];return null});
const liftT=tntSet([70,196,200],[40,34,70],(u,v)=>{const dy=v-8,dx=Math.abs(u-8);if(dy>-5&&dy<4&&dx<5-(dy+5)*.5&&dy<0||(dy>=0&&dy<4.5&&dx<1.3))return [236,250,250];return null});
const atlasData=actx.getImageData(0,0,AW,AH).data;

/* ============================ blocks ============================ */
const B=[null];
function def(name,t,o={}){B.push(Object.assign({name,t:Array.isArray(t)?t:[t,t,t]},o));return B.length-1}
const GRASS=def('Grass',[T.grassTop,T.grassSide,T.dirt]),DIRT=def('Dirt',T.dirt),STONE=def('Stone',T.stone),
  COBBLE=def('Cobblestone',T.cobble),SAND=def('Sand',T.sand),LOG=def('Log',[T.logTop,T.logSide,T.logTop]),
  PLANKS=def('Planks',T.planks),LEAVES=def('Leaves',T.leaves,{soft:1}),GLASS=def('Glass',T.glass,{glass:1}),BRICK=def('Bricks',T.brick);
const CONCRETE=CONC.map((c,i)=>def(c[0]+' block',concTiles[i]));
const GOLD=def('Gold',T.gold),LAMP=def('Lamp',T.lamp,{glow:1}),OBSIDIAN=def('Obsidian (blast-proof)',T.obsidian,{hard:1}),
  BEDROCK=def('Bedrock',T.bedrock,{hard:1,unbreakable:1,noPick:1});
const TNT=def('TNT',tntT,{tnt:{r:4,fuse:3}}),MEGA=def('Mega TNT',megaT,{tnt:{r:8,fuse:4}}),
  CLUSTER=def('Cluster TNT',clusT,{tnt:{r:3,fuse:3,cluster:1}}),NUKE=def('Nuke',nukeT,{tnt:{r:20,fuse:6,nuke:1}}),
  DRILL=def('Drill TNT',drillT,{tnt:{r:3,fuse:3,drill:1}});
const SNOW=def('Snow',T.snow),ICE=def('Ice',T.ice,{glass:1}),QUARTZ=def('Quartz',T.quartz),STONEBRICK=def('Stone bricks',T.stoneBrick),
  MOSSY=def('Mossy cobblestone',T.mossy),COPPER=def('Copper',T.copper),BASALT=def('Basalt',T.basalt),TERRA=def('Terracotta',T.terracotta);
const GRAVEL=def('Gravel',T.gravel,{falls:1});B[SAND].falls=1;
const BHOLE=def('Black hole TNT',holeT,{tnt:{r:6,fuse:3,hole:1},mod:'blackhole'}),
  ROCKET=def('Rocket blast',tntT,{tnt:{r:3.2,fuse:0},noPick:1});
const ASH=def('Ashstone',T.ash),MAGMA=def('Magma',T.magma,{glow:1}),EMBER=def('Ember crystal',T.ember,{glow:1}),BONE=def('Bone block',T.bone),
  CAP=def('Ember cap',T.cap),RIFT=def('Rift portal',T.rift,{glass:1,pass:1}),WATER=def('Water',T.water,{glass:1,pass:1,fluid:1}),
  CACTUS=def('Cactus',[T.cactusTop,T.cactusSide,T.cactusTop]);
const DOOR=def('Door',[T.planks,T.doorLow,T.planks],{door:1}),DOORTOP=def('Door (top half)',[T.planks,T.doorHigh,T.planks],{door:1,noPick:1}),
  BED=def('Bed',[T.bedTop,T.bedSide,T.planks],{bed:1}),TABLE=def('Table',T.planks),CHAIR=def('Chair',T.planks),
  SHELF=def('Bookshelf',[T.planks,T.shelf,T.planks]),CABINET=def('Cabinet',[T.planks,T.cabinet,T.planks]);
const FRAME=def('Item frame',T.frame),STAND=def('Armour stand',T.planks),STANDTOP=def('Armour stand (top)',T.planks,{noPick:1});
const SANDSTONE=def('Sandstone',[T.sandTop,T.sandSide,T.sandTop]),HAY=def('Hay bale',[T.hayTop,T.haySide,T.hayTop]),
  PUMPKIN=def('Pumpkin',[T.pumpkinTop,T.pumpkinSide,T.pumpkinTop]),JACKO=def('Jack o’lantern',[T.pumpkinTop,T.jackFace,T.pumpkinTop],{glow:1}),
  LANTERN=def('Lantern',T.lantern,{glow:1}),FLOWER_R=def('Red flower',T.petalR),FLOWER_Y=def('Yellow flower',T.petalY);
// the Furniture Mod
const SOFA=def('Sofa',T.fabric,{mod:'furniture'}),COFFEE=def('Coffee table',T.planks,{mod:'furniture'}),FLAMP=def('Floor lamp',T.shade,{glow:1,mod:'furniture'}),
  PLANT=def('Potted plant',T.leaves,{mod:'furniture'}),RUG=def('Rug',T.rug,{mod:'furniture'}),TV=def('TV',T.darkMetal,{mod:'furniture'}),
  FRIDGE=def('Fridge',[T.fridge,T.fridge,T.fridge],{mod:'furniture'}),STOVE=def('Stove',[T.stoveTop,T.stoveSide,T.darkMetal],{mod:'furniture'}),
  COUNTER=def('Kitchen counter',[T.marble,T.cabinet,T.planks],{mod:'furniture'});
const BIRCH=def('Birch log',[T.birchTop,T.birchSide,T.birchTop]),BLEAVES=def('Birch leaves',T.birchLeaves,{soft:1});
const CHERRY=def('Cherry log',[T.logTop,T.cherrySide,T.logTop]),CLEAVES=def('Cherry blossom',T.cherryLeaves,{soft:1}),
  GLOWSTONE=def('Glowstone',T.glowstone,{glow:1}),MUDBRICK=def('Mud bricks',T.mudBrick),PRISMARINE=def('Prismarine',T.prismarine),MOSS=def('Moss block',T.moss);
// special TNT: Freeze turns the blast zone to ice and snow (and defuses lit TNT), Lava leaves a glowing magma crater,
// Forest grows trees and flowers instead of blowing anything up, Anti-gravity throws everything high into the sky
const FREEZE=def('Freeze TNT',freezeT,{tnt:{r:6,fuse:3,freeze:1}}),LAVATNT=def('Lava TNT',lavaT,{tnt:{r:4.5,fuse:3,lava:1}}),
  FOREST=def('Forest TNT',forestT,{tnt:{r:7,fuse:3,forest:1}}),LIFT=def('Anti-gravity TNT',liftT,{tnt:{r:5,fuse:3,lift:1}});
const PASS=new Uint8Array(256);PASS[RIFT]=PASS[WATER]=1;// blocks you walk through
PASS[FLOWER_R]=PASS[FLOWER_Y]=PASS[RUG]=1;
const LIGHTER=100,LAUNCHER=101,EGG0=110;// spawn eggs: EGG0 + mob type
const BLASTER=120,ROCKETL=121,CAR=122,JETPACK=123,FIREWORK=124,TABLET=125;// mod items
const SWORD0=130,ARMOR0=140;// swords: stone, iron, diamond; armour: iron, gold, diamond × helmet, chestplate, leggings, boots
const SWORDS=['Stone','Iron','Diamond'],ARM_MATS=['Iron','Gold','Diamond'],ARM_PARTS=['helmet','chestplate','leggings','boots'];
const isSword=id=>id>=SWORD0&&id<SWORD0+3,isArmor=id=>id>=ARMOR0&&id<ARMOR0+12,swordDmg=id=>isSword(id)?id-SWORD0+2:1;
const SHAPE_NAMES=['Full blocks','Slabs','Vertical slabs'];

/* ============================ world ============================ */
// World size comes from ?size= (used when joining a room) or the World size setting.
const SIZES=[128,256,384],QS=new URLSearchParams(location.search);
const W=SIZES.includes(+QS.get('size'))?+QS.get('size'):SIZES.includes(S.worldSize)?S.worldSize:128;
// BASE: the Underworld fills y 0..BASE-1; the overworld starts at BASE
const D=W,BASE=28,H=BASE+64,CS=16,N=W*D*H;
const world=new Uint8Array(N),shapes=new Uint8Array(N);
const idx=(x,y,z)=>x+z*W+y*W*D;
const inb=(x,y,z)=>x>=0&&x<W&&z>=0&&z<D&&y>=0&&y<H;
function get(x,y,z){if(y<0)return BEDROCK;if(x<0||z<0||x>=W||z>=D||y>=H)return 0;return world[x+z*W+y*W*D]}
function shp(x,y,z){if(y<0||x<0||z<0||x>=W||z>=D||y>=H)return 0;return shapes[x+z*W+y*W*D]}
// shape bounds: full, bottom slab, top slab, vertical slab at -x, +x, -z, +z
const SB=[[0,0,0,1,1,1],[0,0,0,1,.5,1],[0,.5,0,1,1,1],[0,0,0,.5,1,1],[.5,0,0,1,1,1],[0,0,0,1,1,.5],[0,0,.5,1,1,1]];
// furniture shapes: 7-10 closed door panels (-x,+x,-z,+z), 11-14 the same doors swung open, 15 bed, 16 table, 17-20 chairs (back at -x,+x,-z,+z)
{const t=.1875,DP=[[0,0,0,t,1,1],[1-t,0,0,1,1,1],[0,0,0,1,1,t],[0,0,1-t,1,1,1]];SB.push(...DP,...[3,2,0,1].map(k=>DP[k]),[0,0,0,1,.5625,1],[0,0,0,1,1,1]);
  for(let k=0;k<4;k++)SB.push([.125,0,.125,.875,.625,.875]);
  // 21-24 item frames flat on a wall (-x,+x,-z,+z), 25-26 armour stand (bottom, top)
  const f=.0625,a=.125,b=.875;SB.push([0,a,a,f,b,b],[1-f,a,a,1,b,b],[a,a,0,b,b,f],[a,a,1-f,b,b,1],[.375,0,.375,.625,1,.625],[.375,0,.375,.625,.75,.625])}
// furniture made of several boxes (the collision box above stays one simple box)
const legs=(a,b,h)=>[[a,0,a,a+b,h,a+b],[1-a-b,0,a,1-a,h,a+b],[a,0,1-a-b,a+b,h,1-a],[1-a-b,0,1-a-b,1-a,h,1-a]];
const MODELS=[];MODELS[25]=[[.125,0,.125,.875,.0625,.875],[.4375,.0625,.4375,.5625,1,.5625]];MODELS[26]=[[.4375,0,.4375,.5625,.75,.5625],[.0625,.5,.4375,.9375,.625,.5625]];
// 27-30 sofa (back at -x,+x,-z,+z), 31 coffee table, 32 floor lamp, 33 potted plant, 34 rug, 35-38 TV (screen at -x,+x,-z,+z), 39 lantern, 40 flower
// a model box may carry a 7th number: the tile it uses instead of the block's own
{const P=(...b)=>SB.push(b);for(let k=0;k<4;k++)P(0,0,0,1,.5,1);P(0,0,0,1,.5,1);P(.25,0,.25,.75,1,.75);P(.25,0,.25,.75,.95,.75);P(0,0,0,1,.0625,1);
  for(let k=0;k<4;k++)P(k<2?.375:.0625,0,k<2?.0625:.375,k<2?.625:.9375,.8,k<2?.9375:.625);P(.3125,0,.3125,.6875,.625,.6875);P(.3125,0,.3125,.6875,.8,.6875)}
{const side=[[0,0,0,.25,.95,1],[.75,0,0,1,.95,1],[0,0,0,1,.95,.25],[0,0,.75,1,.95,1]],arms=k=>k<2?[[0,0,0,1,.7,.15],[0,0,.85,1,.7,1]]:[[0,0,0,.15,.7,1],[.85,0,0,1,.7,1]];
  for(let k=0;k<4;k++)MODELS[27+k]=[[0,.1,0,1,.45,1],side[k],...arms(k),...legs(.05,.1,.1).map(b=>[...b,T.planks])];
  MODELS[31]=[[.0625,.375,.0625,.9375,.5,.9375],...legs(.125,.1,.375)];
  MODELS[32]=[[.3,0,.3,.7,.08,.7,T.darkMetal],[.46,.08,.46,.54,.72,.54,T.darkMetal],[.25,.7,.25,.75,1,.75]];
  MODELS[33]=[[.28,0,.28,.72,.4,.72,T.terracotta],[.2,.4,.2,.8,.95,.8]];
  const scr=[[.34,.16,.12,.375,.74,.88],[.625,.16,.12,.66,.74,.88],[.12,.16,.34,.88,.74,.375],[.12,.16,.625,.88,.74,.66]];
  for(let k=0;k<4;k++){const b=SB[35+k];MODELS[35+k]=[[.4375,0,.4375,.5625,.1,.5625],[b[0],.1,b[2],b[3],.8,b[5]],[...scr[k],T.screen]]}
  MODELS[39]=[[.3125,0,.3125,.6875,.5,.6875],[.375,.5,.375,.625,.625,.625,T.darkMetal]];
  MODELS[40]=[[.4375,0,.4375,.5625,.55,.5625,T.stem],[.3125,.5,.3125,.6875,.8,.6875]]}MODELS[15]=[[0,.1875,0,1,.5625,1],...legs(0,.125,.1875)];MODELS[16]=[[0,.8125,0,1,1,1],...legs(.0625,.125,.8125)];
[[.125,.625,.125,.25,1,.875],[.75,.625,.125,.875,1,.875],[.125,.625,.125,.875,1,.25],[.125,.625,.75,.875,1,.875]].forEach((bk,k)=>MODELS[17+k]=[[.125,.5,.125,.875,.625,.875],...legs(.125,.125,.5),bk]);
const C=W/2,FLAT=BASE+20,SEA=BASE+15;
// infinite worlds: the arrays hold a W × D window whose corner sits at OX,OZ in the endless world.
// CLIP limits generation to one chunk column while new land streams in.
let inf=false,OX=0,OZ=0,CLIP=null;
// world seed: shifts every noise lookup and placement roll; seed 0 is the classic world (title screen, multiplayer rooms)
let wseed=0,SX=0,SZ=0;
function setSeed(n){wseed=(+n>>>0)%2147483647;SX=wseed?((hash(wseed,17)*2e5)|0)-1e5:0;SZ=wseed?((hash(wseed,29)*2e5)|0)-1e5:0;siteCache.clear()}
const shash=(a,b)=>hash(a+SX,b+SZ);
const randSeed=()=>1+((Math.random()*2147483000)|0);
function seedFrom(t){t=String(t||'').trim();if(!t)return randSeed();if(/^-?\d+$/.test(t))return (Math.abs(parseInt(t,10))%2147483646)+1;
  let h=7;for(const c of t)h=(Math.imul(h,31)+c.charCodeAt(0))|0;return (Math.abs(h)%2147483646)+1}
function wset(x,y,z,id,sh=0){if(inb(x,y,z)&&(!CLIP||(x>=CLIP[0]&&z>=CLIP[1]&&x<CLIP[2]&&z<CLIP[3]))){const i=idx(x,y,z);world[i]=id;shapes[i]=id?sh:0}}

/* ---------- terrain ---------- */
function biomeAt(x,z){x+=SX;z+=SZ;const t=vnoise(x/70+900,z/70),h=vnoise(x/55,z/55+700);return t>.66?'desert':t<.3?'snow':h>.58?'forest':'plains'}
function heightAt(x0,z0){const d=Math.hypot(x0-C,z0-C),k=clamp((d-18)/14,0,1),x=x0+SX,z=z0+SZ;
  let n=BASE+16+vnoise(x/26,z/26)*12+vnoise(x/8+50,z/8)*2.5;
  const m=vnoise(x/45+200,z/45+90);if(m>.55)n+=(m-.55)*(W>128?78:52)*(.6+vnoise(x/11,z/11)*.6);// mountains
  const l=vnoise(x/30+400,z/30+30);if(l<.3)n-=(.3-l)*48;// lakes
  let h=FLAT*(1-k)+n*k;
  const e=inf?1:clamp(Math.min(x0,z0,W-1-x0,D-1-z0)/14,0,1);h=SEA-7+(h-(SEA-7))*e;// sea all round the edge (not on infinite worlds)
  return clamp(Math.round(h),BASE+4,H-12)}
function genUnderworld(){for(let z=0;z<D;z++)for(let x=0;x<W;x++)undCol(x,z,x,z)}
// one column of the Underworld at local x,z (gx,gz: the same spot in the endless world)
function undCol(x,z,gx,gz){gx+=SX;gz+=SZ;
  const f=2+Math.round(vnoise(gx/14+300,gz/14)*7),c=BASE-3-Math.round(vnoise(gx/16+500,gz/16)*8),pil=vnoise(gx/6+800,gz/6+40)>.8;
  for(let y=0;y<BASE;y++){let id=0;
    if(y===0)id=BEDROCK;else if(y>=BASE-2)id=STONE;else if(pil||y<=f||y>=c)id=y>=c&&hash(gx*7+y,gz*3)<.08?BASALT:ASH;
    if(id)world[idx(x,y,z)]=id}
  if(!pil&&f<=3){world[idx(x,f,z)]=MAGMA;world[idx(x,f-1,z)]=MAGMA}
  else if(!pil&&hash(gx*13+5,gz*7+3)<.012){const th=3+(hash(gx,gz+9)*3|0);// ember shroom
    for(let y=f+1;y<=f+th&&y<c-1;y++)world[idx(x,y,z)]=BONE;const top=Math.min(f+th+1,c-1);
    for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++)wset(x+dx,top,z+dz,CAP)}
  if(!pil&&hash(gx*5+11,gz*11+2)<.02){const n=1+(hash(gx+3,gz)*3|0);for(let k=1;k<=n;k++)if(c-k>f+1)world[idx(x,c-k,z)]=EMBER}}
function surfaceColumn(x,z,h,bio){
  for(let y=BASE;y<=h;y++){let id;
    if(y===h)id=bio==='desert'?SAND:h<=SEA+1?SAND:h>=BASE+42||(bio==='snow'&&h>SEA+1)?SNOW:h>=BASE+34?STONE:GRASS;
    else if(y>h-4)id=bio==='desert'||h<=SEA+1?SAND:h>=BASE+34?STONE:DIRT;else id=STONE;
    world[idx(x,y,z)]=id}
  for(let y=h+1;y<=SEA;y++)world[idx(x,y,z)]=y===SEA&&bio==='snow'?ICE:WATER}
function tree(x,h,z,bio,gx=x,gz=z){if(bio==='desert'){const t=2+(hash(gx,gz+5)*3|0);for(let y=1;y<=t;y++)wset(x,h+y,z,CACTUS);return}
  if(bio!=='snow'&&hash(gx-5,gz+9)<.07){// cherry: a short trunk under a wide, flat pink crown
    const ch=4+(hash(gx,gz)*2|0);
    for(let dy=-1;dy<=1;dy++)for(let dz=-3;dz<=3;dz++)for(let dx=-3;dx<=3;dx++){const r=Math.hypot(dx,dz)+(dy>0?1.2:dy<0?.8:0);
      if(r<=3.2&&!(dx===0&&dz===0&&dy<1)&&!get(x+dx,h+ch+dy,z+dz))wset(x+dx,h+ch+dy,z+dz,CLEAVES)}
    for(let y=1;y<=ch;y++)wset(x,h+y,z,CHERRY);return}
  if(bio!=='snow'&&hash(gx+11,gz-7)<.3){// birch: taller and slimmer than oak
    const bh=5+(hash(gx,gz)*3|0);
    for(let dy=-2;dy<=1;dy++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const r=Math.abs(dx)+Math.abs(dz)+(dy>0?2:dy===-2?1:0);
      if(r<=(dy>=0?2:3)&&!(Math.abs(dx)===2&&Math.abs(dz)===2)&&!(dx===0&&dz===0&&dy<1)&&!get(x+dx,h+bh+dy,z+dz))wset(x+dx,h+bh+dy,z+dz,BLEAVES)}
    wset(x,h+bh+2,z,BLEAVES);for(let y=1;y<=bh;y++)wset(x,h+y,z,BIRCH);return}
  const th=4+(hash(gx,gz)*2|0)+(bio==='snow'?1:0);
  for(let dy=-2;dy<=1;dy++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const r=Math.abs(dx)+Math.abs(dz)+Math.max(0,dy)+(bio==='snow'&&dy<0?0:0);
    if(r<=3&&!(dx===0&&dz===0&&dy<1)&&!get(x+dx,h+th+dy,z+dz))wset(x+dx,h+th+dy,z+dz,LEAVES)}
  if(bio==='snow')wset(x,h+th+2,z,LEAVES);for(let y=1;y<=th;y++)wset(x,h+y,z,LOG)}
// a rift portal: obsidian frame with rift blocks inside, facing +z
function portal(x,y,z){for(let dy=0;dy<5;dy++)for(let dx=0;dx<4;dx++){const edge=dx===0||dx===3||dy===0||dy===4;wset(x+dx,y+dy,z,edge?OBSIDIAN:RIFT)}}
let villages=[],cities=[],city=null,extras=[];
// which structures generate: a Create World choice, saved with the world (multiplayer worlds have all of them)
let structures={village:true,city:true,castle:true,extra:true};
const ALL_STRUCTS={village:true,city:true,castle:true,extra:true};
const structOn=k=>room?true:!!structures[k];
function generate(){inf=false;OX=OZ=0;deco.clear();world.fill(0);shapes.fill(0);villages=[];cities=[];city=null;extras=[];genUnderworld();
  const HM=new Int16Array(W*D),BI=new Array(W*D);
  for(let z=0;z<D;z++)for(let x=0;x<W;x++){const h=heightAt(x,z),b=biomeAt(x,z);HM[x+z*W]=h;BI[x+z*W]=b;surfaceColumn(x,z,h,b)}
  if(structOn('village'))genVillages(HM,BI);
  if(structOn('city'))genCity(HM,BI);
  if(structOn('extra'))genExtras(HM,BI);
  for(let z=3;z<D-3;z++)for(let x=3;x<W-3;x++){const b=BI[x+z*W],h=HM[x+z*W],p=b==='forest'?.035:b==='desert'?.006:b==='snow'?.012:.009;
    if(shash(x*3+7,z*5+1)>=p||Math.hypot(x-C,z-C)<=24||h<=SEA+1||h>=BASE+36)continue;
    if(villages.some(v=>Math.max(Math.abs(x-v.x),Math.abs(z-v.z))<VR()+3))continue;
    if(cities.some(c=>Math.max(Math.abs(x-c.x),Math.abs(z-c.z))<c.R+4))continue;
    if(extras.some(e=>Math.max(Math.abs(x-e.x),Math.abs(z-e.z))<11))continue;
    tree(x,h,z,b,x+SX,z+SZ)}
  for(let z=2;z<D-2;z++)for(let x=2;x<W-2;x++)decorate(x,z,x,z,HM[x+z*W],BI[x+z*W]);
  spawnArea(false)}
// the TNT test buildings around spawn, the rift portal and its twin below, and the Empire Castle
function spawnArea(flat){const g=FLAT+1;
  if(!flat){
  for(let y=g;y<g+12;y++)for(let z=C-10;z<=C-6;z++)for(let x=C+6;x<=C+10;x++){
    if(!(x===C+6||x===C+10||z===C-10||z===C-6))continue;const win=(y-g)%4===2&&(x===C+8||z===C-8);wset(x,y,z,win?GLASS:(y===g+11?COBBLE:BRICK))}
  for(let z=C-9;z<=C-7;z++)for(let x=C+7;x<=C+9;x++)wset(x,g,z,TNT);
  wset(C+8,g,C-6,0);wset(C+8,g+1,C-6,0);
  for(let z=C+5;z<=C+7;z++)for(let x=C-9;x<=C-7;x++)wset(x,g,z,TNT);
  wset(C-8,g+1,C+6,MEGA);
  for(let y=g;y<g+4;y++)wset(C-4,y,C-9,COBBLE);wset(C-4,g+4,C-9,CLUSTER);
  for(let z=C+2;z<=C+4;z++)for(let x=C+6;x<=C+8;x++)wset(x,g,z,GOLD);wset(C+7,g+1,C+3,LAMP);
  for(let k=0;k<4;k++)wset(C-6+k,g+(k>>1),C-2,STONEBRICK,k%2?0:1)}// a little slab staircase
  if(structOn('castle'))genCastle();
  // the rift portal to the Underworld, and its twin down below
  portal(C-12,g,C+12);undergroundPortal(C-12,C+12)}
function undergroundPortal(x,z){let f=BASE-3;while(f>2&&world[idx(x+1,f,z)])f--;while(f>1&&!world[idx(x+1,f-1,z)])f--;
  for(let dz=-2;dz<=3;dz++)for(let dx=-1;dx<=4;dx++){for(let y=f;y<f+6;y++)wset(x+dx,y,z+dz,0);wset(x+dx,f-1,z+dz,ASH)}
  portal(x,f,z)}
function flatWorld(){inf=false;OX=OZ=0;deco.clear();world.fill(0);shapes.fill(0);villages=[];cities=[];city=null;extras=[];genUnderworld();
  for(let z=0;z<D;z++)for(let x=0;x<W;x++)for(let y=BASE;y<=FLAT;y++)world[idx(x,y,z)]=y<FLAT-3?STONE:y<FLAT?DIRT:GRASS;
  if(structOn('city'))genCity(null,null);
  spawnArea(true)}

/* ---------- infinite worlds: new land generates at the edge as you walk ---------- */
// Chunk columns you changed are packed away when they slide out of the window and unpacked when you come back.
let infKind='island',infSt={...ALL_STRUCTS};
const infStore=new Map(),infEdited=new Set(),infVill=new Set(),siteCache=new Map(),REG=128;
const ckey=(cx,cz)=>(cx+OX/CS)+','+(cz+OZ/CS);
// the world border sits 10,000 blocks out on every side; the last 400 blocks before it are the Far Lands
const BORDER=10000,FAR=9600;
// the Far Lands: terrain noise "overflows" into towering sheets of rock with tunnels through them
function farColumn(x,z,gx,gz){const ax=Math.abs(gx)>=FAR,az=Math.abs(gz)>=FAR;
  for(let y=BASE;y<H-3;y++){let d=0;
    if(ax)d=Math.max(d,vnoise(gx/1.7+SX,y/6.5+gz/90)-.08*Math.sin(y*.7+gz*.05));
    if(az)d=Math.max(d,vnoise(gz/1.7+SZ,y/6.5+gx/90)-.08*Math.sin(y*.7+gx*.05));
    const k=(y-BASE)/(H-BASE);if(d>.34+k*k*.5||y<BASE+3)world[idx(x,y,z)]=STONE}// thinner higher up: jagged towers, not a lid
  for(let y=H-4;y>BASE;y--){const i=idx(x,y,z);if(world[i]===STONE&&!world[idx(x,y+1,z)]){world[i]=GRASS;if(world[idx(x,y-1,z)]===STONE)world[idx(x,y-1,z)]=DIRT}}
  for(let y=BASE+3;y<=SEA;y++){const i=idx(x,y,z);if(!world[i])world[i]=WATER}}
// villages and cities: at most one of each per REG × REG region of the endless world, decided by its coordinates
function regionSites(rx,rz){const key=rx+','+rz;if(siteCache.has(key))return siteCache.get(key);
  if(Math.max(Math.abs(rx*REG),Math.abs(rz*REG),Math.abs((rx+1)*REG),Math.abs((rz+1)*REG))>FAR-40){siteCache.set(key,[]);return []}const out=[],far=(x,z,r)=>Math.hypot(x-C,z-C)>r;
  if(infSt.city&&shash(rx*7+1,rz*13+5)<.4){const R=CITY_R(),cx=rx*REG+32+Math.floor(shash(rx,rz*3+1)*(REG-64)),cz=rz*REG+32+Math.floor(shash(rx*3+2,rz)*(REG-64));
    if(far(cx,cz,R+50)){let g=FLAT,ok=true;
      if(infKind==='island'){const hs=[];let wet=0;for(let dz=-R;dz<=R;dz+=4)for(let dx=-R;dx<=R;dx+=4){const h=heightAt(cx+dx,cz+dz);hs.push(h);if(h<=SEA+1)wet++}
        if(wet>hs.length*.25)ok=false;hs.sort((p,q)=>p-q);g=clamp(hs[hs.length>>1],SEA+2,BASE+30)}
      if(ok)out.push({t:'city',x:cx,z:cz,g,r:R+1,R})}}
  if(infSt.village&&infKind==='island')for(let k=0;k<4&&!out.some(o=>o.t==='village');k++){
    const VRr=VR(),vx=rx*REG+22+Math.floor(shash(rx*5+k,rz*7+9)*(REG-44)),vz=rz*REG+22+Math.floor(shash(rx*11+3,rz*5+k)*(REG-44));
    if(!far(vx,vz,VRr+40)||out.some(o=>Math.max(Math.abs(o.x-vx),Math.abs(o.z-vz))<o.r+VRr+4))continue;
    let lo=1e9,hi=-1e9,ok=true;for(let dz=-VRr+1;dz<=VRr-1;dz+=3)for(let dx=-VRr+1;dx<=VRr-1;dx+=3){const h=heightAt(vx+dx,vz+dz);lo=Math.min(lo,h);hi=Math.max(hi,h);if(h<=SEA+1)ok=false}
    if(!ok||hi-lo>7)continue;const b=biomeAt(vx,vz);out.push({t:'village',x:vx,z:vz,g:Math.round((lo+hi)/2),kind:b==='desert'?'desert':b==='snow'?'snow':'grass',r:VRr+1})}
  if(infSt.extra&&infKind==='island')for(let k=0;k<2;k++){const ex=rx*REG+12+Math.floor(shash(rx*13+k*7,rz*3+41)*(REG-24)),ez=rz*REG+12+Math.floor(shash(rx*3+19,rz*17+k*5)*(REG-24));
    if(!far(ex,ez,48)||out.some(o=>Math.max(Math.abs(o.x-ex),Math.abs(o.z-ez))<o.r+12))continue;
    const t=extraType(ex,ez,heightAt,biomeAt,shash(ex*3,ez*7));if(t)out.push({t:'extra',type:t.type,x:ex,z:ez,g:t.g,r:9})}
  siteCache.set(key,out);return out}
function sitesIn(gx0,gz0,gx1,gz1){const out=[];for(let rz=Math.floor(gz0/REG);rz<=Math.floor(gz1/REG);rz++)for(let rx=Math.floor(gx0/REG);rx<=Math.floor(gx1/REG);rx++)out.push(...regionSites(rx,rz));return out}
// generate one 16 × 16 chunk column of an infinite world
function infChunk(cx,cz){const x0=cx*CS,z0=cz*CS,x1=x0+CS,z1=z0+CS;CLIP=[x0,z0,x1,z1];
  for(let z=z0;z<z1;z++)for(let x=x0;x<x1;x++){for(let y=0;y<H;y++){const i=idx(x,y,z);world[i]=0;shapes[i]=0}const gx=x+OX,gz=z+OZ,fd=Math.max(Math.abs(gx),Math.abs(gz));if(fd>=BORDER)continue;undCol(x,z,gx,gz);
    if(fd>=FAR)farColumn(x,z,gx,gz);else if(infKind==='flat')for(let y=BASE;y<=FLAT;y++)world[idx(x,y,z)]=y<FLAT-3?STONE:y<FLAT?DIRT:GRASS;else surfaceColumn(x,z,heightAt(gx,gz),biomeAt(gx,gz))}
  const near=sitesIn(x0+OX-34,z0+OZ-34,x1+OX+34,z1+OZ+34);
  for(const st of near){const lx=st.x-OX,lz=st.z-OZ;if(lx+st.r<x0||lx-st.r>=x1||lz+st.r<z0||lz-st.r>=z1)continue;
    if(st.t==='extra'){buildExtra(st.type,lx,lz,st.g,st.x,st.z);continue}
    if(st.t==='city'){const n=cities.length,k='c'+st.x+','+st.z;buildCity(lx,lz,st.g,st.R,st.x,st.z);if(cities.slice(0,n).some(c=>c.key===k))cities.length=n;else cities[n].key=k}
    else{const n=villages.length,k=st.x+','+st.z;buildVillage(lx,lz,st.g,st.kind,st.x,st.z);if(villages.slice(0,n).some(v=>v.key===k))villages.length=n;else villages[n].key=k}}
  if(infKind==='island')for(let z=z0-2;z<z1+2;z++)for(let x=x0-2;x<x1+2;x++){const gx=x+OX,gz=z+OZ;if(shash(gx*3+7,gz*5+1)>=.035||Math.max(Math.abs(gx),Math.abs(gz))>=FAR-3)continue;
    const b=biomeAt(gx,gz),h=heightAt(gx,gz),p=b==='forest'?.035:b==='desert'?.006:b==='snow'?.012:.009;
    if(shash(gx*3+7,gz*5+1)>=p||Math.hypot(gx-C,gz-C)<=24||h<=SEA+1||h>=BASE+36)continue;
    if(near.some(st=>Math.max(Math.abs(gx-st.x),Math.abs(gz-st.z))<st.r+3))continue;tree(x,h,z,b,gx+SX,gz+SZ)}
  if(infKind==='island')for(let z=z0;z<z1;z++)for(let x=x0;x<x1;x++){const gx=x+OX,gz=z+OZ;if(Math.max(Math.abs(gx),Math.abs(gz))<FAR&&shash(gx*7+3,gz*11+5)<.03)decorate(x,z,gx,gz,heightAt(gx,gz),biomeAt(gx,gz))}
  CLIP=null}
function infGenerate(kind){deco.clear();inf=true;infKind=kind==='flat'?'flat':'island';OX=OZ=0;infSt={...structures};infStore.clear();infEdited.clear();infVill.clear();siteCache.clear();
  world.fill(0);shapes.fill(0);villages=[];cities=[];city=null;extras=[];
  for(let cz=0;cz<D/CS;cz++)for(let cx=0;cx<W/CS;cx++)infChunk(cx,cz);
  spawnArea(infKind==='flat');
  // spawn's buildings, portal and castle can't be regenerated, so their chunks always count as changed
  for(let cz=(C-28)>>4;cz<=(C+28)>>4;cz++)for(let cx=(C-28)>>4;cx<=(C+12)>>4;cx++)infEdited.add(ckey(cx,cz))}
function packCol(cx,cz){const a=[];let prev=-1,n=0;
  for(let y=0;y<H;y++)for(let z=cz*CS;z<cz*CS+CS;z++)for(let x=cx*CS;x<cx*CS+CS;x++){const i=idx(x,y,z),v=world[i]|(shapes[i]<<8);if(v===prev)n++;else{if(n)a.push(prev.toString(36)+'.'+n.toString(36));prev=v;n=1}}
  a.push(prev.toString(36)+'.'+n.toString(36));return a.join(',')}
function unpackCol(cx,cz,s){const r=unrle(s,CS*CS*H);if(!r){infChunk(cx,cz);return}let p=0;
  for(let y=0;y<H;y++)for(let z=cz*CS;z<cz*CS+CS;z++)for(let x=cx*CS;x<cx*CS+CS;x++){const i=idx(x,y,z);world[i]=r[0][p];shapes[i]=r[1][p];p++}}
function infVillagers(){for(const v of villages)if(v.key&&!infVill.has(v.key)&&v.x>12&&v.z>12&&v.x<W-12&&v.z<D-12){infVill.add(v.key);spawnVillagersAt(v)}
  for(const c of cities)if(c.key&&!infVill.has(c.key)&&c.x>12&&c.z>12&&c.x<W-12&&c.z<D-12){infVill.add(c.key);spawnCityFolk(c)}}
// teleport far across an infinite world: rebuild the whole window around the new spot
function infJump(gx,gz){const nc=W/CS,ox=OX,oz=OZ;for(let cz=0;cz<nc;cz++)for(let cx=0;cx<nc;cx++){const k=ckey(cx,cz);if(infEdited.has(k))infStore.set(k,packCol(cx,cz))}
  OX=Math.round((gx-C)/CS)*CS;OZ=Math.round((gz-C)/CS)*CS;villages=[];cities=[];city=null;extras=[];clearEntities();undo=[];lastBoomAct=null;
  for(let cz=0;cz<nc;cz++)for(let cx=0;cx<nc;cx++){const k=ckey(cx,cz);if(infStore.has(k)){unpackCol(cx,cz,infStore.get(k));infStore.delete(k)}else infChunk(cx,cz)}
  if(spawnPt){spawnPt.x+=ox-OX;spawnPt.z+=oz-OZ}dirtyAll();infVillagers()}
// slide the window by dx,dz blocks (whole chunks, one axis at a time)
function infShift(dx,dz){const nc=W/CS,dcx=dx/CS,dcz=dz/CS,WD=W*D,inside=(cx,cz)=>cx>=0&&cz>=0&&cx<nc&&cz<nc;
  for(let cz=0;cz<nc;cz++)for(let cx=0;cx<nc;cx++)if(!inside(cx-dcx,cz-dcz)){const k=ckey(cx,cz);if(infEdited.has(k))infStore.set(k,packCol(cx,cz))}
  // slide in place, row by row, in the order that never overwrites a row before it is copied
  const xs=Math.max(0,-dx),xe=Math.min(W,W-dx),z0=Math.max(0,-dz),z1=Math.min(D,D-dz);
  for(let y=0;y<H;y++)for(let k=0;k<z1-z0;k++){const z=dz<0?z1-1-k:z0+k,t=y*WD+z*W,f=y*WD+(z+dz)*W+dx;
    world.copyWithin(t+xs,f+xs,f+xe);shapes.copyWithin(t+xs,f+xs,f+xe)}
  OX+=dx;OZ+=dz;
  // the chunk meshes slide too; the ones that fell off the far side are reused for the new land
  const old=chunks.slice(),spare=old.filter(ch=>!inside(ch.cx-dcx,ch.cz-dcz));
  for(let cz=0;cz<nc;cz++)for(let cx=0;cx<nc;cx++){const sx=cx+dcx,sz=cz+dcz;let ch;
    if(inside(sx,sz)){ch=old[sz*nc+sx];for(const m of [ch.om,ch.gm,ch.lm]){m.position.x-=dx;m.position.z-=dz}
      if(sx===0||sz===0||sx===nc-1||sz===nc-1)ch.dirty=ch.dirty||2}
    else{ch=spare.pop();const k=ckey(cx,cz);if(infStore.has(k)){unpackCol(cx,cz,infStore.get(k));infStore.delete(k)}else infChunk(cx,cz);
      ch.dirty=2;for(const m of [ch.om,ch.gm,ch.lm])m.visible=false}
    ch.cx=cx;ch.cz=cz;chunks[cz*nc+cx]=ch}
  P.x-=dx;P.z-=dz;if(spawnPt){spawnPt.x-=dx;spawnPt.z-=dz}
  const out=(x,z)=>x<1||z<1||x>W-1||z>D-1;
  for(const m of mobs.slice()){m.x-=dx;m.z-=dz;if(m.hx!=null){m.hx-=dx;m.hz-=dz}if(out(m.x,m.z))removeMob(m);else m.g.position.set(m.x,m.y,m.z)}
  for(const c of cars.slice()){c.x-=dx;c.z-=dz;if(c!==driving&&out(c.x,c.z))removeCar(c);else placeCarMesh(c)}
  for(const v of villages){v.x-=dx;v.z-=dz;v.homes=v.homes.map(([a,b])=>[a-dx,b-dz])}
  villages=villages.filter(v=>v.x>-20&&v.z>-20&&v.x<W+20&&v.z<D+20);for(const c of cities){c.x-=dx;c.z-=dz}cities=cities.filter(c=>c.x>-40&&c.z>-40&&c.x<W+40&&c.z<D+40);
  // lit TNT, flying blocks, pixels, smoke and everything else in the air slide with the land, so new land loading never cancels a blast
  shiftEffects(dx,dz,out);clearPhysics();fallQ.length=0;
  undo=[];lastBoomAct=null;rtDirty=true;syncDeco();infVillagers();if(S.mobs&&mobs.length<24&&Math.random()<.5)naturalMobs(2)}
function shiftEffects(dx,dz,out){
  for(let k=lit.length-1;k>=0;k--){const e=lit[k];e.x-=dx;e.z-=dz;if(out(e.x,e.z))removeLit(k);else e.m.position.set(e.x,e.y,e.z)}
  for(let k=flyers.length-1;k>=0;k--){const f=flyers[k];f.x-=dx;f.z-=dz;if(out(f.x,f.z))removeFlyer(k);else f.m.position.set(f.x,f.y,f.z)}
  for(let i=0;i<DN;i++)if(dl[i]>0){dp[i*3]-=dx;dp[i*3+2]-=dz}
  for(let i=0;i<phigh;i++)if(pl[i]>0){const j=i*3;pp[j]-=dx;pp[j+2]-=dz;prest[i]=0;if(out(pp[j],pp[j+2]))pl[i]=0}
  for(const p of smokes)if(p.on){p.s.position.x-=dx;p.s.position.z-=dz}
  for(const f of fires)if(f.on){f.m.position.x-=dx;f.m.position.z-=dz}
  for(const r of rings)if(r.on){r.m.position.x-=dx;r.m.position.z-=dz}
  for(const r of rockets){r.x-=dx;r.z-=dz;r.g.position.set(r.x,r.y,r.z)}
  for(const f of fireworks){f.x-=dx;f.z-=dz;f.m.position.set(f.x,f.y,f.z)}
  for(const h of holes){h.x-=dx;h.z-=dz;h.g.position.set(h.x,h.y,h.z)}}
// keep the player near the middle of the window: 16 blocks of new land at a time
// the border: a shimmering wall you can't walk, fly or drive through
let borderTex=null,borderWalls=[];
function makeBorder(){const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d');g.fillStyle='rgba(120,190,255,.22)';g.fillRect(0,0,64,64);
  g.fillStyle='rgba(170,225,255,.65)';for(let k=-64;k<128;k+=16){g.beginPath();g.moveTo(k,0);g.lineTo(k+8,0);g.lineTo(k+8-64,64);g.lineTo(k-64,64);g.fill()}
  borderTex=new THREE.CanvasTexture(c);borderTex.wrapS=borderTex.wrapT=THREE.RepeatWrapping;borderTex.repeat.set(24,8);borderTex.magFilter=THREE.NearestFilter;
  borderWalls=[0,1,2,3].map(k=>{const m=new THREE.Mesh(new THREE.PlaneGeometry(192,H+64),new THREE.MeshBasicMaterial({map:borderTex,transparent:true,depthWrite:false,side:THREE.DoubleSide,fog:false}));
    m.rotation.y=k<2?Math.PI/2:0;m.visible=false;scene.add(m);return m})}
let borderTipT=0,farSeen=false;
function borderCheck(dt){const on=inf&&inGame&&!room&&!visiting;
  if(on){const lim=BORDER-.31,o=driving||P;let hit=false;
    if(o.x+OX>lim){o.x=lim-OX;hit=true}if(o.x+OX<-lim){o.x=-lim-OX;hit=true}if(o.z+OZ>lim){o.z=lim-OZ;hit=true}if(o.z+OZ<-lim){o.z=-lim-OZ;hit=true}
    if(hit){if(driving){driving.speed=0}else{P.vx=P.vz=0}if((borderTipT-=dt)<=0){borderTipT=4;tip('You reached the world border')}}
    const far=Math.max(Math.abs(P.x+OX),Math.abs(P.z+OZ))>=FAR;if(far&&!farSeen){farSeen=true;tip('The Far Lands')}else if(!far)farSeen=false}
  if(!on&&!borderTex)return;if(!borderTex)makeBorder();borderTex.offset.y=(borderTex.offset.y+dt*.15)%1;
  const at=[[BORDER-OX,P.z],[-BORDER-OX,P.z],[P.x,BORDER-OZ],[P.x,-BORDER-OZ]];
  borderWalls.forEach((m,k)=>{const [x,z]=at[k],d=k<2?Math.abs(x-P.x):Math.abs(z-P.z);m.visible=on&&d<96;if(m.visible)m.position.set(x,H/2,z)})}
function infCheck(){borderCheck(Math.min(.05,frameDt));if(!inf||!inGame||room||visiting)return;
  if(P.x>C+8)infShift(CS,0);else if(P.x<C-8)infShift(-CS,0);else if(P.z>C+8)infShift(0,CS);else if(P.z<C-8)infShift(0,-CS)}

/* ---------- city: a grid of streets and towers on levelled ground ---------- */
const CITY_R=()=>inf?27:W>=384?38:W>=256?27:16;
function genCity(HM,BI){const R=CITY_R();let tries=0;
  while(!city&&tries++<300){const a=shash(tries,71)*6.283,r=R+26+shash(tries,72)*Math.max(0,W/2-R-34),cx=Math.round(C+Math.cos(a)*r),cz=Math.round(C+Math.sin(a)*r);
    if(cx-R<4||cz-R<4||cx+R>W-5||cz+R>D-5||villages.some(v=>Math.hypot(v.x-cx,v.z-cz)<R+VR()+6))continue;
    let g=FLAT;if(HM){const hs=[];let wet=0;for(let dz=-R;dz<=R;dz+=4)for(let dx=-R;dx<=R;dx+=4){const h=HM[cx+dx+(cz+dz)*W];hs.push(h);if(h<=SEA+1)wet++}
      if(wet>hs.length*.25)continue;hs.sort((p,q)=>p-q);g=clamp(hs[hs.length>>1],SEA+2,BASE+30)}
    buildCity(cx,cz,g,R)}}
function buildCity(cx,cz,g,R,gx=cx,gz=cz){city={x:cx,z:cz,g,R};cities.push(city);
  for(let dz=-R;dz<=R;dz++)for(let dx=-R;dx<=R;dx++){const x=cx+dx,z=cz+dz;
    for(let y=BASE+1;y<g;y++)if(!world[idx(x,y,z)]||world[idx(x,y,z)]===WATER)wset(x,y,z,STONE);
    const road=(dx+R)%11<3||(dz+R)%11<3;wset(x,g,z,road?BASALT:STONEBRICK);
    if(road&&((dx+R)%11===1||(dz+R)%11===1)&&(dx+dz)%4===0)wset(x,g,z,QUARTZ);// lane markings
    for(let y=g+1;y<g+32;y++)wset(x,y,z,0)}
  const WALLS=[BRICK,QUARTZ,STONEBRICK,COBBLE,TERRA,COPPER];
  for(let bz=-R+3;bz+7<=R;bz+=11)for(let bx=-R+3;bx+7<=R;bx+=11){const wall=WALLS[(shash(gx+bx,gz+bz*3)*WALLS.length)|0],
      tall=4+((shash(bx+gx*7,bz)*(R>20?6:4))|0)*3,x0=cx+bx,z0=cz+bz;
    if(bx===-2&&bz===-2){// the middle of the grid is a plaza with a fountain and benches
      for(let dz=0;dz<8;dz++)for(let dx=0;dx<8;dx++){wset(x0+dx,g,z0+dz,(dx+dz)%2?QUARTZ:STONEBRICK);const r=Math.max(Math.abs(dx-3.5),Math.abs(dz-3.5));
        if(r<1)wset(x0+dx,g,z0+dz,WATER);else if(r<2){wset(x0+dx,g+1,z0+dz,QUARTZ,1)}}
      for(const [dx,dz] of [[3,3],[4,4],[3,4],[4,3]])wset(x0+dx,g+1,z0+dz,0);wset(x0+3,g+1,z0+3,QUARTZ);wset(x0+3,g+2,z0+3,LAMP);
      for(const [dx,dz] of [[0,0],[7,0],[0,7],[7,7]]){wset(x0+dx,g+1,z0+dz,COBBLE);wset(x0+dx,g+2,z0+dz,LAMP)}
      for(const dz of [3,4]){wset(x0,g+1,z0+dz,CHAIR,17);wset(x0+7,g+1,z0+dz,CHAIR,18)}
      continue}
    for(let y=g+1;y<=g+tall;y++)for(let dz=0;dz<8;dz++)for(let dx=0;dx<8;dx++){const edge=dx===0||dx===7||dz===0||dz===7;
      if(!edge){if((y-g)%3===0)wset(x0+dx,y,z0+dz,PLANKS);continue}// floors
      const corner=(dx===0||dx===7)&&(dz===0||dz===7),win=!corner&&(y-g)%3===2&&(dx+dz)%2===1;wset(x0+dx,y,z0+dz,win?GLASS:wall)}
    for(let dz=0;dz<8;dz++)for(let dx=0;dx<8;dx++)wset(x0+dx,g+tall+1,z0+dz,dx===0||dx===7||dz===0||dz===7?wall:STONEBRICK);
    for(const dx of [3,4]){wset(x0+dx,g+1,z0,DOOR,9);wset(x0+dx,g+2,z0,DOORTOP,9);wset(x0+dx,g+1,z0+1,0);wset(x0+dx,g+2,z0+1,0)}// front doors
    for(let fy=g+1;fy+1<g+tall;fy+=3)if(fy===g+1){// a table, chairs and bookshelves downstairs, bedrooms above
        wset(x0+5,fy,z0+4,TABLE,16);wset(x0+4,fy,z0+4,CHAIR,17);wset(x0+6,fy,z0+4,CHAIR,18);for(const dx of [1,2])for(const dy of [0,1])wset(x0+dx,fy+dy,z0+6,SHELF)}
      else{wset(x0+2,fy,z0+5,BED,15);wset(x0+5,fy,z0+5,BED,15);wset(x0+6,fy,z0+2,CABINET);wset(x0+1,fy,z0+2,TABLE,16)}
    wset(x0+3,g+tall+2,z0+3,LAMP);wset(x0+4,g+tall+2,z0+4,LAMP)}
  for(let dz=-R+1;dz<=R;dz+=11)for(let dx=-R+1;dx<=R;dx+=11){wset(cx+dx,g+1,cz+dz,COBBLE);wset(cx+dx,g+2,cz+dz,COBBLE);wset(cx+dx,g+3,cz+dz,LAMP)}}// street lamps

/* ---------- Empire Castle: a pale fortress in the Rift, built around the arrival portal ---------- */
function genCastle(){const x0=C-24,x1=C,z0=C+1,z1=C+25,fl=6,top=BASE-3;
  for(let z=z0-2;z<=z1+2;z++)for(let x=x0-2;x<=x1+2;x++){for(let y=1;y<fl;y++)wset(x,y,z,y===fl-1?ASH:STONE);wset(x,fl,z,QUARTZ);for(let y=fl+1;y<=top;y++)wset(x,y,z,0)}
  for(let z=z0;z<=z1;z++)for(let x=x0;x<=x1;x++){const wall=x===x0||x===x1||z===z0||z===z1;
    if(!wall){if((x+z)%6===0)wset(x,fl,z,OBSIDIAN);continue}// floor inlay
    for(let y=fl+1;y<=fl+8;y++)wset(x,y,z,y===fl+4?OBSIDIAN:QUARTZ);if((x+z)%2===0)wset(x,fl+9,z,QUARTZ)}// walls and crenellations
  for(const [tx,tz] of [[x0,z0],[x1,z0],[x0,z1],[x1,z1]])// corner towers
    for(let y=fl+1;y<=Math.min(fl+13,top);y++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const e=Math.abs(dx)===2||Math.abs(dz)===2;
      if(y===fl+13){if(e&&(dx+dz)%2===0)wset(tx+dx,y,tz+dz,QUARTZ);continue}
      if(y===fl+12)wset(tx+dx,y,tz+dz,OBSIDIAN);else if(e)wset(tx+dx,y,tz+dz,(y-fl)%4===3&&(dx===0||dz===0)?GLASS:QUARTZ);else wset(tx+dx,y,tz+dz,0)}
  for(let y=fl+1;y<=fl+4;y++)for(let x=C-14;x<=C-10;x++)wset(x,y,z1,y===fl+4&&(x===C-14||x===C-10)?QUARTZ:0);// south gate
  // the throne keep at the south end of the courtyard
  const kx0=C-19,kx1=C-5,kz0=C+16,kz1=C+21;
  for(let y=fl+1;y<=fl+7;y++)for(let z=kz0;z<=kz1;z++)for(let x=kx0;x<=kx1;x++){const e=x===kx0||x===kx1||z===kz0||z===kz1;
    wset(x,y,z,y===fl+7?(e?OBSIDIAN:QUARTZ):e?((y-fl)%3===2&&x%3===0?GLASS:STONEBRICK):0)}
  for(let y=fl+1;y<=fl+3;y++){wset(C-12,y,kz0,0);wset(C-12,y,kz1,0)}
  for(let x=C-13;x<=C-11;x++)wset(x,fl+1,kz0+3,GOLD);wset(C-12,fl+2,kz0+4,GOLD);wset(C-12,fl+3,kz0+4,GOLD);// the throne
  for(const [lx,lz] of [[C-20,C+5],[C-4,C+5],[C-20,C+13],[C-4,C+13]]){for(let y=fl+1;y<=fl+3;y++)wset(lx,y,lz,OBSIDIAN);wset(lx,fl+4,lz,LAMP)}}

/* ---------- more structures: pyramids, igloos, windmills, lighthouses, shipwrecks, ruins, wizard towers ---------- */
// what fits at x,z: shipwrecks sink in deep water, lighthouses stand on coasts, the rest follows the biome
function extraType(x,z,hAt,bAt,rnd){const h=hAt(x,z);if(h<=SEA-3)return {type:'shipwreck',g:h};if(h<=SEA+1)return null;
  let lo=1e9,hi=-1e9;for(let dz=-6;dz<=6;dz+=3)for(let dx=-6;dx<=6;dx+=3){const v=hAt(x+dx,z+dz);lo=Math.min(lo,v);hi=Math.max(hi,v)}
  if(hi-lo>5||lo<=SEA)return null;const g=Math.round((lo+hi)/2),b=bAt(x,z);
  if([[12,0],[-12,0],[0,12],[0,-12]].some(([a,c])=>hAt(x+a,z+c)<=SEA)&&rnd<.7)return {type:'lighthouse',g};
  if(b==='desert')return {type:'pyramid',g};if(b==='snow')return {type:'igloo',g};
  if(b==='forest')return {type:rnd<.5?'wizard':'ruins',g};return {type:rnd<.5?'windmill':'ruins',g}}
function genExtras(HM,BI){const want=W===128?4:W===256?10:18,hAt=(a,b)=>HM[clamp(a,0,W-1)+clamp(b,0,D-1)*W],bAt=(a,b)=>BI[clamp(a,0,W-1)+clamp(b,0,D-1)*W];let tries=0,n=0;
  while(n<want&&tries++<600){const x=10+Math.floor(shash(tries*3+1,977)*(W-20)),z=10+Math.floor(shash(977,tries*5+2)*(D-20));
    if(Math.hypot(x-C,z-C)<36||villages.some(v=>Math.max(Math.abs(x-v.x),Math.abs(z-v.z))<v.R+12)||cities.some(c=>Math.max(Math.abs(x-c.x),Math.abs(z-c.z))<c.R+12)||extras.some(e=>Math.hypot(e.x-x,e.z-z)<24))continue;
    const t=extraType(x,z,hAt,bAt,shash(x*3,z*7));if(!t)continue;buildExtra(t.type,x,z,t.g);n++}}
function buildExtra(t,x,z,g,gx=x,gz=z){extras.push({x,z,t});const R=(a,b)=>shash(gx*7+a,gz*13+b),ring=(dx,dz)=>Math.hypot(dx,dz);
  const ground=(r,top,mat)=>{for(let dz=-r;dz<=r;dz++)for(let dx=-r;dx<=r;dx++){const xx=x+dx,zz=z+dz;
      for(let y=g-1;y>BASE+1;y--){const id=get(xx,y,zz);if(id&&id!==WATER&&id!==LEAVES&&id!==LOG&&id!==BLEAVES&&id!==BIRCH&&id!==CLEAVES&&id!==CHERRY)break;wset(xx,y,zz,mat)}if(top)wset(xx,g,zz,top)}},
    clear=(r,h)=>{for(let dz=-r;dz<=r;dz++)for(let dx=-r;dx<=r;dx++)for(let y=g+1;y<=g+h;y++)wset(x+dx,y,z+dz,0)},
    door=(dx,dz,sh)=>{wset(x+dx,g+1,z+dz,DOOR,sh);wset(x+dx,g+2,z+dz,DOORTOP,sh)};
  switch(t){
    case 'pyramid':ground(7,SANDSTONE,SANDSTONE);clear(7,12);
      for(let L=0;L<8;L++){const s=7-L;for(let dz=-s;dz<=s;dz++)for(let dx=-s;dx<=s;dx++)wset(x+dx,g+1+L,z+dz,L===7?GOLD:(L%3===1&&(Math.abs(dx)===s||Math.abs(dz)===s)?TERRA:SANDSTONE))}
      for(let y=g+1;y<=g+3;y++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)wset(x+dx,y,z+dz,0);// the treasure chamber
      for(let dz=-7;dz<=-3;dz++)for(let y=g+1;y<=g+2;y++)wset(x,y,z+dz,0);
      wset(x,g+4,z,LAMP);wset(x-2,g+1,z+2,GOLD);wset(x+2,g+1,z+2,GOLD);wset(x,g+1,z+2,CABINET);wset(x-2,g+1,z-2,LANTERN,39);wset(x+2,g+1,z-2,LANTERN,39);
      for(let dx=-1;dx<=1;dx++)wset(x+dx,g-1,z,TNT);break;// the old trap under the floor
    case 'igloo':ground(5,SNOW,SNOW);clear(5,7);
      for(let dy=0;dy<=5;dy++)for(let dz=-5;dz<=5;dz++)for(let dx=-5;dx<=5;dx++){const d=Math.hypot(dx,dy*1.1,dz);if(d<=4.4)wset(x+dx,g+1+dy,z+dz,d>3.4?SNOW:0)}
      for(let dz=-4;dz<=-3;dz++)for(let y=g+1;y<=g+2;y++)wset(x,y,z+dz,0);for(let dz=-3;dz<=3;dz++)for(let dx=-3;dx<=3;dx++)if(ring(dx,dz)<3.4)wset(x+dx,g,z+dz,ICE);
      wset(x+2,g+1,z+1,BED,15);wset(x-2,g+1,z+1,LANTERN,39);wset(x,g+1,z+2,CABINET);break;
    case 'windmill':ground(3,COBBLE,COBBLE);clear(3,13);
      for(let y=g+1;y<=g+9;y++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const e=Math.abs(dx)===2||Math.abs(dz)===2,c=Math.abs(dx)===2&&Math.abs(dz)===2;
        wset(x+dx,y,z+dz,!e?0:c?LOG:((y-g)%4===3&&(dx===0||dz===0))?GLASS:y<=g+4?COBBLE:PLANKS)}
      for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)wset(x+dx,g+10,z+dz,BRICK);for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++)wset(x+dx,g+11,z+dz,BRICK);wset(x,g+12,z,BRICK,1);
      door(0,-2,9);wset(x,g+8,z-3,LOG);// the sails turn on a log hub
      for(let k=1;k<=5;k++){for(const [a,b] of [[k,0],[-k,0],[0,k],[0,-k]]){wset(x+a,g+8+b,z-3,k===1?PLANKS:CONCRETE[0]);const o=a?[0,a>0?-1:1]:[b>0?1:-1,0];if(k>1)wset(x+a+o[0],g+8+b+o[1],z-3,PLANKS)}}
      wset(x+3,g+1,z+1,HAY);wset(x+3,g+1,z+2,HAY);wset(x+3,g+2,z+1,HAY);wset(x-3,g+1,z+2,HAY);wset(x,g+4,z,LANTERN,39);break;
    case 'lighthouse':ground(4,STONEBRICK,STONEBRICK);clear(4,22);
      for(let y=g+1;y<=g+16;y++)for(let dz=-3;dz<=3;dz++)for(let dx=-3;dx<=3;dx++){const d=ring(dx,dz);if(d>2.6)continue;wset(x+dx,y,z+dz,d>1.6?(Math.floor((y-g-1)/3)%2?CONCRETE[1]:CONCRETE[0]):0)}
      door(0,-2,9);for(let dz=-4;dz<=4;dz++)for(let dx=-4;dx<=4;dx++)if(ring(dx,dz)<=3.6)wset(x+dx,g+17,z+dz,STONEBRICK,1);
      for(let y=g+18;y<=g+19;y++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const d=ring(dx,dz);if(d<.5)wset(x+dx,y,z+dz,LAMP);else if(d<=1.6)wset(x+dx,y,z+dz,GLASS)}
      for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)if(ring(dx,dz)<=1.6)wset(x+dx,g+20,z+dz,CONCRETE[1]);wset(x,g+21,z,CONCRETE[1],1);break;
    case 'shipwreck':for(let dx=-6;dx<=6;dx++){const w=Math.abs(dx)>=5?1:2;for(let dz=-w;dz<=w;dz++){if(R(dx,dz)<.15)continue;
        const side=Math.abs(dz)===w||Math.abs(dx)===6;wset(x+dx,g+1,z+dz,PLANKS);if(side)for(let y=g+2;y<=g+3-(dx>2?1:0);y++)if(R(dx*3+y,dz)>.2)wset(x+dx,y,z+dz,y===g+3?LOG:PLANKS)}}
      {const mh=3+Math.floor(R(5,5)*5);for(let y=g+2;y<=g+1+mh;y++)wset(x,y,z,LOG);if(mh>5)for(let k=-2;k<=2;k++)wset(x,g+mh,z+k,LOG)}
      wset(x+3,g+2,z,CABINET);wset(x-3,g+2,z,GOLD);wset(x-4,g+2,z+1,GOLD);break;
    case 'ruins':for(let i=0;i<8;i++){const a=i/8*6.283,px=x+Math.round(Math.cos(a)*6),pz=z+Math.round(Math.sin(a)*6),hgt=2+Math.floor(R(i,1)*5);
        for(let y=g-2;y<=g;y++)if(!get(px,y,pz))wset(px,y,pz,COBBLE);for(let y=g+1;y<=g+hgt;y++)wset(px,y,pz,R(i,y)<.4?MOSSY:STONEBRICK);
        if(R(i,9)<.5)wset(px+(R(i,3)<.5?1:-1),g+1,pz+(R(i,4)<.5?1:-1),R(i,5)<.5?MOSSY:COBBLE,1)}
      for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++)wset(x+dx,g+1,z+dz,STONEBRICK,1);wset(x,g+1,z,STONEBRICK);wset(x,g+2,z,GOLD);
      wset(x-1,g+2,z-1,LANTERN,39);wset(x+1,g+2,z+1,LANTERN,39);break;
    case 'wizard':ground(4,STONEBRICK,STONEBRICK);clear(4,22);
      for(let y=g+1;y<=g+14;y++)for(let dz=-3;dz<=3;dz++)for(let dx=-3;dx<=3;dx++){const d=ring(dx,dz);if(d>3.2)continue;
        if(d>2.2)wset(x+dx,y,z+dz,(y-g)%4===0?OBSIDIAN:((y-g)%4===2&&(dx===0||dz===0))?GLASS:QUARTZ);
        else if(d>1.4&&y<=g+2&&R(dx*5+y,dz)<.7)wset(x+dx,y,z+dz,SHELF);else wset(x+dx,y,z+dz,0)}
      for(let L=0;L<6;L++){const r=3.6-L*.62;for(let dz=-4;dz<=4;dz++)for(let dx=-4;dx<=4;dx++)if(ring(dx,dz)<=r)wset(x+dx,g+15+L,z+dz,CONCRETE[6])}wset(x,g+21,z,LAMP);
      door(0,-3,9);wset(x,g+1,z,TABLE,16);wset(x,g+2,z,LANTERN,39);wset(x+1,g+1,z+1,EMBER);wset(x-1,g+1,z+1,EMBER);for(let y=g+5;y<=g+13;y+=4)wset(x,y,z,LAMP);break}}
// flowers and the odd pumpkin on open grass
function decorate(x,z,gx,gz,h,b){if((b!=='plains'&&b!=='forest')||get(x,h,z)!==GRASS||get(x,h+1,z))return;const r=shash(gx*7+3,gz*11+5);
  if(r<.02)wset(x,h+1,z,shash(gx,gz*3)<.5?FLOWER_R:FLOWER_Y,40);else if(r<.022)wset(x,h+1,z,PUMPKIN)}

/* ---------- villages (Villagers Mod) ---------- */
// big villages (a wall ring and 16 plots) on big and infinite worlds, compact ones (4 homes and a wall) on 128 maps
const VR=()=>inf||W>128?17:11;
function genVillages(HM,BI){const want=W===128?1:W===256?3:5,R=VR();let tries=0;
  while(villages.length<want&&tries++<400){const a=shash(tries,91)*6.283,r=R+21+shash(tries,92)*Math.max(0,W/2-R-41),vx=Math.round(C+Math.cos(a)*r),vz=Math.round(C+Math.sin(a)*r);
    if(vx<R+3||vz<R+3||vx>W-R-4||vz>D-R-4||villages.some(v=>Math.hypot(v.x-vx,v.z-vz)<R*2+10))continue;
    let lo=1e9,hi=-1e9,ok=true;for(let dz=-R+1;dz<=R-1;dz+=3)for(let dx=-R+1;dx<=R-1;dx+=3){const h=HM[vx+dx+(vz+dz)*W];lo=Math.min(lo,h);hi=Math.max(hi,h);if(h<=SEA+1)ok=false}
    if(!ok||hi-lo>(R>11?7:4))continue;const b=BI[vx+vz*W];buildVillage(vx,vz,Math.round((lo+hi)/2),b==='desert'?'desert':b==='snow'?'snow':'grass')}}
function buildVillage(vx,vz,g,kind,gx=vx,gz=vz){const R=VR(),big=R>11,top=kind==='desert'?SAND:kind==='snow'?SNOW:GRASS,wr=R-1;
  for(let dz=-R;dz<=R;dz++)for(let dx=-R;dx<=R;dx++){const x=vx+dx,z=vz+dz;
    for(let y=BASE+1;y<=g;y++)if(!world[idx(x,y,z)]||world[idx(x,y,z)]===WATER)wset(x,y,z,y===g?top:DIRT);wset(x,g,z,top);for(let y=g+1;y<g+16;y++)wset(x,y,z,0)}
  for(let k=-wr;k<=wr;k++){wset(vx+k,g,vz,GRAVEL);wset(vx,g,vz+k,GRAVEL)}
  // a low wall all round, with a gate where each path leaves
  for(let k=-wr;k<=wr;k++)for(const [x,z] of [[vx+k,vz-wr],[vx+k,vz+wr],[vx-wr,vz+k],[vx+wr,vz+k]]){if(Math.abs(k)<=1)continue;
    const m=kind==='desert'?TERRA:shash(x-vx+gx,(z-vz+gz)*3)<.3?MOSSY:COBBLE;wset(x,g+1,z,m);wset(x,g+2,z,m);if(k%2===0)wset(x,g+3,z,m,1)}
  for(const [dx,dz] of [[2,-wr],[-2,-wr],[2,wr],[-2,wr],[-wr,2],[-wr,-2],[wr,2],[wr,-2]])wset(vx+dx,g+3,vz+dz,LAMP);
  // well
  for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++){wset(vx+dx,g+1,vz+dz,dx||dz?COBBLE:0);wset(vx+dx,g,vz+dz,dx||dz?COBBLE:WATER);wset(vx+dx,g+4,vz+dz,PLANKS,1)}
  for(const [dx,dz] of [[-1,-1],[1,-1],[-1,1],[1,1]])for(let y=g+2;y<=g+3;y++)wset(vx+dx,y,vz+dz,LOG);
  // plots: a home in each corner by the well, then (big villages) more houses of every kind and a farm in each corner
  const homes=[],TYPES=['hut','cottage','library','smithy','stall','tower','cottage','hut'];let hn=0;
  for(const [qx,qz] of [[-1,-1],[1,-1],[-1,1],[1,1]]){const plots=[[6,6,-qx,0,'home']];
    if(big)plots.push([13,6,0,-qz,'any'],[6,13,-qx,0,'any'],[13,13,0,0,'farm']);
    for(const [ax,az,ddx,ddz,want] of plots){const hx=vx+qx*ax,hz=vz+qz*az,
        t=want==='home'?(hn++%2?'cottage':'hut'):want==='farm'?'farm':TYPES[(shash(gx+qx*ax*7,gz+qz*az*13)*TYPES.length)|0];
      if(buildHouse(t,hx,hz,g,ddx,ddz,kind))homes.push([hx,hz])}}
  villages.push({x:vx,z:vz,g,homes,R})}
// one village plot, 5 × 5, with its door facing (ddx,ddz). Returns true when someone sleeps there.
function buildHouse(t,hx,hz,g,ddx,ddz,kind){const desert=kind==='desert',wall=desert?TERRA:PLANKS,roof=desert?TERRA:kind==='snow'?STONEBRICK:BRICK,
    sx=Math.abs(ddz),sz=Math.abs(ddx),side=(a,b)=>a<0?0:a>0?1:b<0?2:3,
    at=(u,v,id,sh=0,dy=1)=>wset(hx+u*ddx+v*sx,g+dy,hz+u*ddz+v*sz,id,sh),// u: toward the door, v: across
    door=()=>{const ds=7+side(ddx,ddz);wset(hx+ddx*2,g+1,hz+ddz*2,DOOR,ds);wset(hx+ddx*2,g+2,hz+ddz*2,DOORTOP,ds)},
    walls=(h,mat,win)=>{for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const e=Math.abs(dx)===2||Math.abs(dz)===2,c=Math.abs(dx)===2&&Math.abs(dz)===2;wset(hx+dx,g,hz+dz,COBBLE);
      for(let y=g+1;y<=g+h;y++)wset(hx+dx,y,hz+dz,e?(c?LOG:(win&&(y-g)%3===2&&(dx===0||dz===0)?GLASS:mat(y))):0)}},
    flat=(y,m)=>{for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)wset(hx+dx,y,hz+dz,m);for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++)wset(hx+dx,y+1,hz+dz,m,1)},
    posts=(h)=>{for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)wset(hx+dx,g,hz+dz,COBBLE);for(const [dx,dz] of [[-2,-2],[2,-2],[-2,2],[2,2]])for(let y=g+1;y<=g+h;y++)wset(hx+dx,y,hz+dz,LOG)},
    chairBack=17+side(ddx,ddz);
  if(!ddx&&!ddz){ddx=1}
  switch(t){
    case 'hut':walls(3,()=>wall,true);flat(g+4,desert?TERRA:STONEBRICK);door();wset(hx,g+4,hz,LAMP);
      at(-1,1,BED,15);at(-1,-1,TABLE,16);at(0,-1,CHAIR,chairBack);return true;
    case 'cottage':walls(3,y=>y===g+1?(desert?TERRA:COBBLE):wall,true);flat(g+4,roof);wset(hx,g+5,hz,roof);wset(hx,g+6,hz,roof,1);door();wset(hx,g+4,hz,LAMP);
      at(-1,-1,BED,15);at(-1,1,CABINET);at(1,1,SHELF);at(1,1,SHELF,0,2);return true;
    case 'library':walls(4,()=>desert?TERRA:STONEBRICK,true);flat(g+5,roof);door();wset(hx,g+5,hz,LAMP);
      for(const v of [-1,0,1])for(const dy of [1,2,3])at(-1,v,SHELF,0,dy);for(const dy of [1,2])at(1,-1,SHELF,0,dy);at(0,0,TABLE,16);at(0,1,CHAIR,17+side(sx,sz));return false;
    case 'smithy':posts(3);flat(g+4,desert?TERRA:STONEBRICK);wset(hx,g+4,hz,LAMP);
      at(-1,-1,COBBLE);at(-1,-1,COBBLE,0,2);at(-1,-1,COBBLE,0,3);at(-1,0,MAGMA);at(-1,1,COBBLE);at(1,1,GOLD,1);at(0,1,TABLE,16);return false;
    case 'stall':posts(3);for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++)wset(hx+dx,g+4,hz+dz,CONCRETE[((dx*sx+dz*sz)&1)?0:1+((hx+hz)&3)],1);
      for(const v of [-1,0,1])at(1,v,TABLE,16);at(-1,-1,CABINET);at(-1,1,CABINET);at(-1,0,LAMP);return false;
    case 'tower':walls(8,()=>desert?TERRA:COBBLE,true);for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){wset(hx+dx,g+9,hz+dz,STONEBRICK);
        if((Math.abs(dx)===2||Math.abs(dz)===2)&&(dx+dz)%2===0)wset(hx+dx,g+10,hz+dz,STONEBRICK)}
      wset(hx,g+10,hz,LAMP);door();at(-1,1,BED,15);return true;
    case 'farm':for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const e=Math.abs(dx)===2||Math.abs(dz)===2;
        if(e){wset(hx+dx,g,hz+dz,LOG);if(dx===2&&dz===2){wset(hx+dx,g+1,hz+dz,HAY);wset(hx+dx,g+2,hz+dz,HAY)}else if(dx===-2&&dz===2)wset(hx+dx,g+1,hz+dz,PUMPKIN);continue}if(dx===0){wset(hx+dx,g,hz+dz,WATER);continue}wset(hx+dx,g,hz+dz,DIRT);wset(hx+dx,g+1,hz+dz,desert?CACTUS:LEAVES,desert?0:1)}
      return false}
  return false}

/* ---------- saves ---------- */
const SAVEKEY='build:world'+(W===128?'':'-'+W);
function rleAll(){const out=[];let prev=-1,n=0;for(let i=0;i<N;i++){const v=world[i]|(shapes[i]<<8);if(v===prev)n++;else{if(n)out.push(prev.toString(36)+'.'+n.toString(36));prev=v;n=1}}
  out.push(prev.toString(36)+'.'+n.toString(36));return out.join(',')}
function unrle(s,n){if(typeof s!=='string')return null;const w=new Uint8Array(n),sh=new Uint8Array(n);let p=0;
  for(const t of s.split(',')){const [a,b]=t.split('.'),v=parseInt(a,36),k=parseInt(b,36),id=v&255,sp=v>>8;
    if(!(v>=0)||!(k>0)||p+k>n||id>=B.length||sp>=SB.length)return null;w.fill(id,p,p+k);sh.fill(sp,p,p+k);p+=k}
  return p===n?[w,sh]:null}
function unrleAll(s){const r=unrle(s,N);if(!r)return false;world.set(r[0]);shapes.set(r[1]);return true}
// each world saves to its own slot in the browser cache; build:worldList is the index
let curWorld=null;// {id,name} — the slot the open world saves into
function listWorlds(){try{const l=JSON.parse(localStorage.getItem('build:worldList')||'[]');return Array.isArray(l)?l.filter(w=>w&&typeof w.id==='string'):[]}catch(e){return[]}}
function saveWorldList(l){try{localStorage.setItem('build:worldList',JSON.stringify(l.slice(0,30)))}catch(e){}}
function loadWorldFile(id){try{return JSON.parse(localStorage.getItem('build:world:'+id)||'null')}catch(e){return null}}
// one-time: move the old single save into its own named slot
function importLegacySave(){try{const d=localStorage.getItem(SAVEKEY);if(!d)return;const l=listWorlds();
  if(!l.some(w=>w.legacy)){const id='w'+Date.now().toString(36);localStorage.setItem('build:world:'+id,d);l.unshift({id,name:'My world',size:W,at:Date.now(),legacy:true});saveWorldList(l)}
  localStorage.removeItem(SAVEKEY)}catch(e){}}
function saveSP(){if(room||visiting||!inGame)return;writeWorld(curWorld&&curWorld.id,curWorld&&curWorld.name)}
function writeWorld(id,name){if(!id)id='w'+Date.now().toString(36)+Math.random().toString(36).slice(2,6);
  try{localStorage.setItem('build:world:'+id,JSON.stringify({v:3,size:W,h:H,name:str(name,24)||'My world',w:rleAll(),p:[P.x,P.y,P.z,P.yaw,P.pitch],b:blasted,
  m:mobs.map(m=>[m.t,fx2(m.x),fx2(m.y),fx2(m.z),m.col]),sp:spawnPt?[spawnPt.x,spawnPt.y,spawnPt.z,spawnPt.free?1:0]:null,
  seed:wseed,ar:P.armor,dc:[...deco],
  inf:inf?{k:infKind,ox:OX,oz:OZ,st:infSt,e:[...infEdited],s:[...infStore],v:[...infVill]}:null}));
  const l=listWorlds(),e=l.find(w=>w.id===id);if(e){e.at=Date.now();e.size=W;e.inf=inf?1:0}else l.unshift({id,name:str(name,24)||'My world',size:W,at:Date.now(),inf:inf?1:0});saveWorldList(l)}catch(e){tip('The world could not be saved: this browser’s cache is full')}}
function loadSP(id){importLegacySave();let d=null;
  try{if(id){d=loadWorldFile(id);if(d)curWorld={id,name:str(d.name,24)||'My world'}}
  else{const l=listWorlds().filter(w=>w.size===W).sort((a,b)=>(b.at||0)-(a.at||0));
    if(l.length){d=loadWorldFile(l[0].id);if(d)curWorld={id:l[0].id,name:str(l[0].name,24)||'My world'}}}}catch(e){}
  if(!d)return false;let dy=0;
  if(d.v===3){if(d.size!==W||d.h!==H||!unrleAll(d.w))return false;inf=false;OX=OZ=0;villages=[];cities=[];city=null;extras=[];const q=d.inf;
    if(q&&typeof q==='object'&&Number.isInteger(q.ox)&&Number.isInteger(q.oz)&&q.ox%CS===0&&q.oz%CS===0){inf=true;infKind=q.k==='flat'?'flat':'island';OX=q.ox;OZ=q.oz;
      const st=q.st||{};infSt={village:!!st.village,city:!!st.city,castle:!!st.castle,extra:st.extra!==false};infStore.clear();infEdited.clear();infVill.clear();siteCache.clear();
      if(Array.isArray(q.e))for(const k of q.e)if(typeof k==='string')infEdited.add(k);
      if(Array.isArray(q.s))for(const a of q.s)if(Array.isArray(a)&&typeof a[0]==='string'&&typeof a[1]==='string')infStore.set(a[0],a[1]);
      if(Array.isArray(q.v))for(const k of q.v)if(typeof k==='string')infVill.add(k)}}
  else if(d.v===2&&W===128){// a world saved before the Underworld: lift it up and dig the Underworld under it
    const r=unrle(d.w,128*128*64);if(!r)return false;world.fill(0);shapes.fill(0);genUnderworld(true);
    for(let y=0;y<64&&y+BASE<H;y++){const s=y*128*128,t=(y+BASE)*W*D;world.set(r[0].subarray(s,s+128*128),t);shapes.set(r[1].subarray(s,s+128*128),t)}
    for(let i=BASE*W*D;i<(BASE+1)*W*D;i++)if(world[i]===BEDROCK)world[i]=STONE;dy=BASE}
  else return false;
  if(Array.isArray(d.m)){for(const a of d.m.slice(0,60))if(Array.isArray(a)&&a.length===5&&a.every(Number.isFinite)&&a[0]>=0&&a[0]<MOBS.length){const m=spawnMob(a[0]|0,a[1],a[2]+dy,a[3],a[4]);if(m&&m.t===5){m.hx=m.x;m.hz=m.z}}}else naturalMobs(8);
  if(Array.isArray(d.p)&&d.p.every(Number.isFinite)){[P.x,P.y,P.z,P.yaw,P.pitch]=d.p;P.y+=dy}blasted=+d.b||0;
  if(Array.isArray(d.sp)&&d.sp.length>=3&&d.sp.every(Number.isFinite))spawnPt={x:d.sp[0],y:d.sp[1],z:d.sp[2],free:!!d.sp[3]};
  setSeed(Number.isInteger(d.seed)&&d.seed>0?d.seed:0);
  P.armor=[0,1,2,3].map(p=>Array.isArray(d.ar)&&isArmor(d.ar[p])&&((d.ar[p]-ARMOR0)&3)===p?d.ar[p]:0);
  deco.clear();if(Array.isArray(d.dc))for(const e of d.dc.slice(0,2000)){if(!Array.isArray(e)||typeof e[0]!=='string')continue;const v=e[1];
    if(Number.isInteger(v)&&v>0&&v<256)deco.set(e[0],v);else if(Array.isArray(v)&&v.length===4&&v.every((a,p)=>a===0||(isArmor(a)&&((a-ARMOR0)&3)===p)))deco.set(e[0],v.slice())}
  return true}

/* ============================ three.js ============================ */
let renderer;try{renderer=new THREE.WebGLRenderer({antialias:true})}catch(e){
  const m=$('#title .foot')||document.body;m.textContent='Your browser could not start 3D graphics (WebGL). Close the browser completely and open it again. If ray tracing was on, it is off now.';
  try{const s=JSON.parse(localStorage.getItem('build:settings')||'{}');s.rt=0;localStorage.setItem('build:settings',JSON.stringify(s))}catch(_){}throw e}
renderer.autoClear=false;
renderer.setPixelRatio(Math.min(devicePixelRatio,1.5));renderer.setSize(innerWidth,innerHeight);
$('#game').appendChild(renderer.domElement);
const scene=new THREE.Scene();scene.background=new THREE.Color(0x8ec9ff);scene.fog=new THREE.Fog(0x8ec9ff,50,125);
const camera=new THREE.PerspectiveCamera(75,innerWidth/innerHeight,.05,600);camera.rotation.order='YXZ';
const tex=new THREE.CanvasTexture(atlas);tex.magFilter=THREE.NearestFilter;tex.minFilter=THREE.NearestMipmapLinearFilter;
tex.anisotropy=Math.min(8,renderer.capabilities.getMaxAnisotropy());
const opaqueMat=new THREE.MeshLambertMaterial({map:tex,vertexColors:true,alphaTest:.5});
const glassMat=new THREE.MeshLambertMaterial({map:tex,vertexColors:true,transparent:true,depthWrite:false});
const glowMat=new THREE.MeshBasicMaterial({map:tex,vertexColors:true});
const blockMat=new THREE.MeshLambertMaterial({map:tex,vertexColors:true,alphaTest:.5});
// sunlight: a sky/ground hemisphere fill plus one directional sun (or moon) that casts soft shadows around the player
const hemi=new THREE.HemisphereLight(0xe4f0ff,0xb3a48f,.7),sunL=new THREE.DirectionalLight(0xfff0d2,.45);
renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;
sunL.shadow.mapSize.set(2048,2048);sunL.shadow.bias=-.0005;sunL.shadow.normalBias=.03;
{const c=sunL.shadow.camera;c.left=c.bottom=-60;c.right=c.top=60;c.near=1;c.far=420}
scene.add(hemi,sunL,sunL.target);

// face table: direction, axis, base shade, which tile (0 top,1 side,2 bottom), corners
const FACES=[
 {d:[-1,0,0],a:0,s:.8,f:1,v:[[0,1,0],[0,0,0],[0,1,1],[0,0,1]]},
 {d:[1,0,0],a:0,s:.8,f:1,v:[[1,1,1],[1,0,1],[1,1,0],[1,0,0]]},
 {d:[0,-1,0],a:1,s:.52,f:2,v:[[1,0,1],[0,0,1],[1,0,0],[0,0,0]]},
 {d:[0,1,0],a:1,s:1,f:0,v:[[0,1,1],[1,1,1],[0,1,0],[1,1,0]]},
 {d:[0,0,-1],a:2,s:.66,f:1,v:[[1,0,0],[0,0,0],[1,1,0],[0,1,0]]},
 {d:[0,0,1],a:2,s:.9,f:1,v:[[0,0,1],[1,0,1],[0,1,1],[1,1,1]]}];
for(const F of FACES){const t1=(F.a+1)%3,t2=(F.a+2)%3;F.ao=F.v.map(v=>{const e1=[0,0,0],e2=[0,0,0];e1[t1]=v[t1]?1:-1;e2[t2]=v[t2]?1:-1;return [e1,e2]})}
function uvOf(fi,x,y,z){switch(fi){case 0:return [z,y];case 1:return [1-z,y];case 2:return [x,1-z];case 3:return [1-x,z];case 4:return [1-x,y];default:return [x,y]}}
const AOL=[.5,.68,.84,1];
function occ(x,y,z){const id=get(x,y,z);return id!==0&&!B[id].glass&&shp(x,y,z)===0?1:0}
const chunks=[];
for(let cz=0;cz<D/CS;cz++)for(let cx=0;cx<W/CS;cx++){
  const ch={cx,cz,dirty:true,om:new THREE.Mesh(new THREE.BufferGeometry(),opaqueMat),gm:new THREE.Mesh(new THREE.BufferGeometry(),glassMat),lm:new THREE.Mesh(new THREE.BufferGeometry(),glowMat)};
  ch.om.castShadow=ch.om.receiveShadow=ch.gm.receiveShadow=true;
  scene.add(ch.om,ch.gm,ch.lm);chunks.push(ch)}
const chunkAt=(cx,cz)=>(cx<0||cz<0||cx>=W/CS||cz>=D/CS)?null:chunks[cz*(W/CS)+cx];
function setGeo(mesh,A){const g=new THREE.BufferGeometry();
  g.setAttribute('position',new THREE.Float32BufferAttribute(A.p,3));g.setAttribute('uv',new THREE.Float32BufferAttribute(A.u,2));
  g.setAttribute('color',new THREE.Float32BufferAttribute(A.c,3));g.setIndex(A.i);g.computeVertexNormals();mesh.geometry.dispose();mesh.geometry=g}
function buildChunk(ch){
  const nb=()=>({p:[],u:[],c:[],i:[]}),o=nb(),gl=nb(),lm=nb(),x0=ch.cx*CS,z0=ch.cz*CS,ao=[3,3,3,3];
  for(let y=0;y<H;y++)for(let z=z0;z<z0+CS;z++)for(let x=x0;x<x0+CS;x++){
    const i=x+z*W+y*W*D,id=world[i];if(!id)continue;const b=B[id],bb=SB[shapes[i]],md=MODELS[shapes[i]];
    if(md){const A=b.glow?lm:b.glass?gl:o;for(const q of md)for(let fi=0;fi<6;fi++){const F=FACES[fi],a=F.a;// furniture: every box, flat shaded
        if(F.d[a]<0?q[a]===0:q[a+3]===1){const nx=x+F.d[0],ny=y+F.d[1],nz2=z+F.d[2],n=get(nx,ny,nz2);if(n&&shp(nx,ny,nz2)===0&&!B[n].glass)continue}
        const tl=q[6]!=null?q[6]:b.t[F.f],tc=tl%COLS,tr=(tl/COLS)|0,n0=A.p.length/3,sh=b.glow?1:F.s*.94;
        for(let k=0;k<4;k++){const v=F.v[k],lx=q[0]+v[0]*(q[3]-q[0]),ly=q[1]+v[1]*(q[4]-q[1]),lz=q[2]+v[2]*(q[5]-q[2]),uv=uvOf(fi,lx,ly,lz);A.p.push(x+lx,y+ly,z+lz);
          A.u.push((tc+clamp(uv[0],.003,.997))/COLS,1-(tr+1-clamp(uv[1],.003,.997))/ROWS);A.c.push(sh,sh,sh)}
        A.i.push(n0,n0+1,n0+2,n0+2,n0+1,n0+3)}continue}
    for(let fi=0;fi<6;fi++){const F=FACES[fi],a=F.a,edge=F.d[a]<0?bb[a]===0:bb[a+3]===1;
      const nx=x+F.d[0],ny=y+F.d[1],nz2=z+F.d[2];
      if(edge){const n=get(nx,ny,nz2);if(n&&shp(nx,ny,nz2)===0&&(b.glass||!B[n].glass))continue}
      const A=b.glow?lm:b.glass?gl:o,tl=b.t[F.f],tc=tl%COLS,tr=(tl/COLS)|0,base=b.glow?1:F.s,n0=A.p.length/3;
      for(let k=0;k<4;k++){const v=F.v[k],lx=bb[0]+v[0]*(bb[3]-bb[0]),ly=bb[1]+v[1]*(bb[4]-bb[1]),lz=bb[2]+v[2]*(bb[5]-bb[2]);
        if(b.glow||b.glass)ao[k]=3;else{const [e1,e2]=F.ao[k];
          const s1=occ(nx+e1[0],ny+e1[1],nz2+e1[2]),s2=occ(nx+e2[0],ny+e2[1],nz2+e2[2]),c3=occ(nx+e1[0]+e2[0],ny+e1[1]+e2[1],nz2+e1[2]+e2[2]);
          ao[k]=s1&&s2?0:3-(s1+s2+c3)}
        const sh=base*AOL[ao[k]],uv=uvOf(fi,lx,ly,lz);A.p.push(x+lx,y+ly,z+lz);
        A.u.push((tc+clamp(uv[0],.003,.997))/COLS,1-(tr+1-clamp(uv[1],.003,.997))/ROWS);A.c.push(sh,sh,sh)}
      if(ao[0]+ao[3]>ao[1]+ao[2])A.i.push(n0,n0+1,n0+3,n0,n0+3,n0+2);else A.i.push(n0,n0+1,n0+2,n0+2,n0+1,n0+3)}}
  setGeo(ch.om,o);setGeo(ch.gm,gl);setGeo(ch.lm,lm);for(const m of [ch.om,ch.gm,ch.lm]){m.position.set(0,0,0);m.visible=true}ch.dirty=false}
function markDirty(x,z){rtDirty=true;const cx=x>>4,cz=z>>4,lx=x&15,lz=z&15;
  for(let ax=lx===0?-1:0;ax<=(lx===15?1:0);ax++)for(let az=lz===0?-1:0;az<=(lz===15?1:0);az++){const ch=chunkAt(cx+ax,cz+az);if(ch)ch.dirty=true}}
function dirtyAll(){rtDirty=true;for(const ch of chunks)ch.dirty=true;syncDeco()}

// shaded textured cubes for flying blocks, lit TNT and held items
function shadeGeo(g,one){const c=new Float32Array(g.attributes.position.count*3),Sx=[.8,.8,1,.52,.9,.66];
  for(let f=0;f<6;f++)for(let k=0;k<4;k++){const i=(f*4+k)*3;c[i]=c[i+1]=c[i+2]=one?1:Sx[f]}g.setAttribute('color',new THREE.BufferAttribute(c,3));return g}
const geoCache={};
function blockGeo(id,s=.98){const key=id+'_'+s;if(geoCache[key])return geoCache[key];
  const g=new THREE.BoxGeometry(s,s,s),uv=g.attributes.uv,t=B[id].t,ft=[t[1],t[1],t[0],t[2],t[1],t[1]];
  for(let f=0;f<6;f++){const c=ft[f]%COLS,r=ft[f]/COLS|0;for(let k=0;k<4;k++){const i=f*4+k;uv.setXY(i,(c+uv.getX(i))/COLS,1-(r+1-uv.getY(i))/ROWS)}}
  return geoCache[key]=shadeGeo(g,B[id].glow)}
function shapeMesh(id,s,size){const m=new THREE.Mesh(blockGeo(id,size),blockMat),bb=SB[s];
  m.scale.set(bb[3]-bb[0],bb[4]-bb[1],bb[5]-bb[2]);m.position.set((bb[0]+bb[3])/2-.5,(bb[1]+bb[4])/2-.5,(bb[2]+bb[5])/2-.5);
  const g=new THREE.Group();g.add(m);return g}

/* ============================ sky, sun, stars, clouds ============================ */
const SKY_DAY=new THREE.Color(0x8ec9ff),SKY_DUSK=new THREE.Color(0xf59a6a),SKY_NIGHT=new THREE.Color(0x0a1028),skyC=new THREE.Color();
const cloudMat=new THREE.MeshBasicMaterial({color:0xffffff,transparent:true,opacity:.85});
const clouds=[];for(let i=0;i<18;i++){const m=new THREE.Mesh(new THREE.BoxGeometry(8+hash(i,1)*14,2,6+hash(i,2)*10),cloudMat);
  m.position.set(hash(i,3)*(W+100)-50,FLAT+38+hash(i,4)*5,hash(i,5)*(D+100)-50);scene.add(m);clouds.push(m)}
for(let i=18;i<(W/128)**2*18;i++){const m=clouds[i%18].clone();m.position.set(hash(i,3)*(W+100)-50,FLAT+38+hash(i,4)*5,hash(i,5)*(D+100)-50);scene.add(m);clouds.push(m)}
// sky dome: the horizon matches the fog colour, the zenith is a deeper blue (or near black at night)
const skyDome=new THREE.Mesh(new THREE.SphereGeometry(300,24,12),new THREE.ShaderMaterial({side:THREE.BackSide,depthWrite:false,depthTest:false,fog:false,
  uniforms:{hor:{value:new THREE.Color()},zen:{value:new THREE.Color()}},
  vertexShader:'varying vec3 vP;void main(){vP=position;gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}',
  fragmentShader:'uniform vec3 hor,zen;varying vec3 vP;void main(){float h=normalize(vP).y;gl_FragColor=vec4(mix(hor,zen,pow(clamp(h,0.,1.),.55)),1.);}'}));
skyDome.renderOrder=-10;skyDome.frustumCulled=false;scene.add(skyDome);
const ZEN_DAY=new THREE.Color(0x3d7ee0),ZEN_NIGHT=new THREE.Color(0x02030b),STORM_C=new THREE.Color();
const sun=new THREE.Mesh(new THREE.PlaneGeometry(26,26),new THREE.MeshBasicMaterial({color:0xfff3b8,fog:false}));
const moon=new THREE.Mesh(new THREE.PlaneGeometry(16,16),new THREE.MeshBasicMaterial({color:0xe4ebff,fog:false}));
scene.add(sun,moon);
const stars=new THREE.Points((()=>{const g=new THREE.BufferGeometry(),a=[];for(let i=0;i<700;i++){const u=hash(i,71)*2-1,t=hash(i,72)*Math.PI*2,r=Math.sqrt(1-u*u);
  a.push(Math.cos(t)*r*420,Math.abs(u)*420,Math.sin(t)*r*420)}g.setAttribute('position',new THREE.Float32BufferAttribute(a,3));return g})(),
  new THREE.PointsMaterial({color:0xffffff,size:2,sizeAttenuation:false,fog:false,transparent:true,opacity:0}));
scene.add(stars);
let tod=S.time,light=1,envMode=0,rtDirty=true,sunPow=1;const sunDir=new THREE.Vector3(0,1,0);
function updateSky(dt){if(S.daycycle)tod=(tod+dt/1200)%1;
  const a=tod*Math.PI*2,sy=Math.sin(a),cx=camera.position.x,cy=camera.position.y,cz=camera.position.z;
  sunDir.set(Math.cos(a),sy,.225).normalize();sunPow=clamp(sy*4,0,1);if(sy<0){sunDir.negate();sunPow=clamp(-sy*4,0,1)*.35}
  sun.position.set(cx+Math.cos(a)*400,cy+sy*400,cz+90);sun.lookAt(camera.position);
  moon.position.set(cx-Math.cos(a)*400,cy-sy*400,cz-90);moon.lookAt(camera.position);stars.position.set(cx,cy-40,cz);
  if(sy>.25)skyC.copy(SKY_DAY);else if(sy>0)skyC.copy(SKY_DUSK).lerp(SKY_DAY,sy/.25);else if(sy>-.2)skyC.copy(SKY_DUSK).lerp(SKY_NIGHT,-sy/.2);else skyC.copy(SKY_NIGHT);
  light=clamp(.3+sy*1.6,.3,1);
  // the Underworld and underwater have their own air
  const cb=inGame?get(Math.floor(camera.position.x),Math.floor(camera.position.y),Math.floor(camera.position.z)):0;
  envMode=cb===WATER?2:inGame&&camera.position.y<BASE-.5?1:0;
  if(envMode===1){skyC.set(0xe9ecf3);light=.92;scene.fog.near=4;scene.fog.far=46}// the Rift: a pale white haze
  else if(envMode===2){skyC.set(0x1d4f9a);scene.fog.near=1;scene.fog.far=16}
  else{const ff=W>128?170:125;scene.fog.far=inf?Math.min(ff,W/2-8):ff;scene.fog.near=Math.min(50,scene.fog.far*.5)}
  sun.visible=moon.visible=stars.visible=envMode===0;for(const c of clouds)c.visible=envMode===0;
  if(wk>0&&envMode===0){skyC.lerp(STORM_C.setScalar(.42*light+.08),wk*(weather===2?.75:.55));light*=1-wk*(weather===2?.3:.18);scene.fog.far*=1-wk*.35;scene.fog.near*=1-wk*.5}
  scene.background.copy(skyC);scene.fog.color.copy(skyC);opaqueMat.color.setScalar(light);glassMat.color.setScalar(light);blockMat.color.setScalar(light);pixMat.color.setScalar(light);
  stars.material.opacity=clamp(-sy*3,0,.9);cloudMat.color.setScalar(.35+light*.65);
  skyDome.visible=envMode===0;skyDome.position.copy(camera.position);skyDome.material.uniforms.hor.value.copy(skyC);
  skyDome.material.uniforms.zen.value.copy(ZEN_NIGHT).lerp(ZEN_DAY,clamp(sy*3+.4,0,1)).lerp(skyC,.25+wk*.6);for(const c of clouds)c.scale.y=1+wk*1.5;
  // the sun light follows the player; snapping to the shadow texel grid stops shadow edges crawling as you walk
  const sh=S.shadows&&!S.rt&&envMode===0&&sunPow>.02;sunL.castShadow=!!sh;
  sunL.intensity=S.rt||envMode!==0?0:.45*sunPow*(1-wk*.85);hemi.intensity=1.15-sunL.intensity;
  const q=120/2048,fx=Math.round(cx/q)*q,fy=Math.round(cy/q)*q,fz=Math.round(cz/q)*q;
  sunL.target.position.set(fx,fy,fz);sunL.position.set(fx+sunDir.x*200,fy+sunDir.y*200,fz+sunDir.z*200)}

/* ============================ weather: rain, snow, thunder and lightning ============================ */
// weather: 0 clear, 1 rain (snow in snowy places), 2 thunderstorm. wk eases in and out so the sky darkens smoothly.
let weather=0,wk=0,weatherT=240+Math.random()*360,boltT=6,rainSnd=null;
const RAIN_N=1600,rainPos=new Float32Array(RAIN_N*6),rainFloor=new Float32Array(RAIN_N),rainSpd=new Float32Array(RAIN_N);
const rainGeo=new THREE.BufferGeometry();rainGeo.setAttribute('position',new THREE.BufferAttribute(rainPos,3));
const rainMat=new THREE.LineBasicMaterial({color:0xaabbd6,transparent:true,opacity:0,depthWrite:false});
const rainMesh=new THREE.LineSegments(rainGeo,rainMat);rainMesh.frustumCulled=false;rainMesh.visible=false;scene.add(rainMesh);
const snowPos=new Float32Array(RAIN_N*3),snowGeo=new THREE.BufferGeometry();snowGeo.setAttribute('position',new THREE.BufferAttribute(snowPos,3));
const snowMesh=new THREE.Points(snowGeo,new THREE.PointsMaterial({color:0xffffff,size:.12,transparent:true,opacity:0,depthWrite:false}));snowMesh.frustumCulled=false;snowMesh.visible=false;scene.add(snowMesh);
const boltMat=new THREE.LineBasicMaterial({color:0xeef4ff,transparent:true,opacity:0,fog:false});
const bolt=new THREE.Line(new THREE.BufferGeometry(),boltMat);bolt.frustumCulled=false;scene.add(bolt);let boltLife=0;
// the highest block a drop at (x,z) would land on, looking down from y0
function dropFloor(x,y0,z){const bx=Math.floor(x),bz=Math.floor(z);if(bx<0||bz<0||bx>=W||bz>=D)return -50;
  for(let y=Math.min(H-1,Math.floor(y0));y>0;y--){const id=world[bx+bz*W+y*W*D];if(id&&!PASS[id])return y+1;if(id===WATER)return y+.9}return 0}
function resetDrop(i,cx,cy,cz,spread){const x=cx+(Math.random()-.5)*spread,z=cz+(Math.random()-.5)*spread,y=cy+8+Math.random()*22;
  rainFloor[i]=dropFloor(x,cy+30,z);rainSpd[i]=18+Math.random()*8;
  const j=i*6;rainPos[j]=rainPos[j+3]=x;rainPos[j+2]=rainPos[j+5]=z;rainPos[j+1]=y;rainPos[j+4]=y+.55;
  snowPos[i*3]=x;snowPos[i*3+1]=y;snowPos[i*3+2]=z}
function setWeather(w,quiet){weather=w;weatherT=w?120+Math.random()*240:300+Math.random()*500;if(!quiet&&inGame)tip(['The sky clears','It starts to rain','A thunderstorm rolls in'][w])}
function lightning(){const a=Math.random()*6.283,d=8+Math.random()*44,x=P.x+Math.cos(a)*d,z=P.z+Math.sin(a)*d,bx=Math.floor(x),bz=Math.floor(z);
  const gy=dropFloor(x,H-1,z);if(gy<=0)return;const top=gy+70,pts=[];let px=x,pz=z;
  for(let y=top;y>gy;y-=3+Math.random()*3){pts.push(px,y,pz);px+=(Math.random()-.5)*2.4;pz+=(Math.random()-.5)*2.4}pts.push(x,gy,z);
  bolt.geometry.dispose();bolt.geometry=new THREE.BufferGeometry();bolt.geometry.setAttribute('position',new THREE.Float32BufferAttribute(pts,3));
  boltLife=.35;flashV=Math.min(.9,flashV+.55);fireball(x,gy+.3,z,1.2,.35);for(let i=0;i<6;i++)spawnSmoke(x+(Math.random()-.5)*2,gy+.5,z+(Math.random()-.5)*2,1.4,1.6,.8,.5);
  const dist=Math.hypot(x-P.x,z-P.z);if(ac){const t0=dist/340;setTimeout(()=>{noise('lowpass',2600,80,.5*Math.max(.25,1-dist/90),2.4);tone('sine',60,25,.25,1.6)},t0*1000)}
  // lightning sets off TNT near where it lands, and knocks nearby mobs flying
  if(canEdit())for(let dy=-2;dy<=1;dy++)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){const id=get(bx+dx,gy-1+dy,bz+dz);if(id&&B[id].tnt)ignite(bx+dx,gy-1+dy,bz+dz)}
  for(const m of mobs){const md=Math.hypot(m.x-x,m.z-z);if(md<3){m.vy=8;m.vx+=(m.x-x)/(md||1)*6;m.vz+=(m.z-z)/(md||1)*6;m.ground=false;m.air=1;m.flee=4;m.hurt=.4}}
  if(inGame&&dist<3){P.vy=Math.max(P.vy,7);P.vx+=(P.x-x)*3;P.vz+=(P.z-z)*3;P.ground=false}}
function updateWeather(dt){const on=S.weather&&inGame&&envMode===0&&mode!=='title';
  if(on&&!room&&(weatherT-=dt)<=0)setWeather(weather?0:Math.random()<.35?2:1);
  const want=on&&weather?1:0;wk+=(want-wk)*Math.min(1,dt*.4);if(wk<.01&&!want)wk=0;
  boltLife-=dt;boltMat.opacity=boltLife>0?Math.min(1,boltLife*5)*(Math.random()<.7?1:.3):0;bolt.visible=boltLife>0;
  if(on&&weather===2&&wk>.6&&(boltT-=dt)<=0){boltT=4+Math.random()*10;lightning()}
  // rain hiss follows how hard it rains
  if(ac){if(!rainSnd&&wk>0){const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();s.buffer=noiseBuf;s.loop=true;f.type='lowpass';f.frequency.value=1600;g.gain.value=0;
      s.connect(f).connect(g).connect(master);s.start();rainSnd={s,g}}
    if(rainSnd){rainSnd.g.gain.value=wk*(snowy()?.015:.09);if(wk===0){rainSnd.s.stop();rainSnd=null}}}
  rainMesh.visible=snowMesh.visible=false;if(wk<=0)return;
  const cx=camera.position.x,cy=camera.position.y,cz=camera.position.z,sn=snowy(),n=Math.floor(RAIN_N*Math.min(1,wk)*(weather===2?1:.7));
  if(!updateWeather.init){updateWeather.init=1;for(let i=0;i<RAIN_N;i++)resetDrop(i,cx,cy,cz,48)}
  for(let i=0;i<RAIN_N;i++){const j=i*6;let y=rainPos[j+1];
    if(sn){y-=dt*2.2;snowPos[i*3]+=Math.sin(y*1.7+i)*dt*.6}else y-=rainSpd[i]*dt;
    const fx=rainPos[j]-cx,fz=rainPos[j+2]-cz;
    if(y<rainFloor[i]||y<cy-20||Math.abs(fx)>26||Math.abs(fz)>26){if(!sn&&y<rainFloor[i]&&rainFloor[i]>cy-12&&Math.random()<.04)spawnChip(rainPos[j],rainFloor[i]+.05,rainPos[j+2],(Math.random()-.5)*.6,1.2,(Math.random()-.5)*.6,.7,.78,.9,.2,.04,9);
      resetDrop(i,cx,cy,cz,48);continue}
    rainPos[j+1]=y;rainPos[j+4]=y+.55;snowPos[i*3+1]=y}
  rainGeo.setDrawRange(0,n*2);snowGeo.setDrawRange(0,n);
  if(sn){snowMesh.visible=true;snowGeo.attributes.position.needsUpdate=true;snowMesh.material.opacity=.9*wk}
  else{rainMesh.visible=true;rainGeo.attributes.position.needsUpdate=true;rainMat.opacity=.5*wk;rainMat.color.setScalar(.55+light*.35)}}
const snowy=()=>biomeAt(Math.floor(P.x)+OX,Math.floor(P.z)+OZ)==='snow'||P.y>BASE+44;

/* ============================ outline ============================ */
const outline=new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(1,1,1)),new THREE.LineBasicMaterial({color:0x111111,transparent:true,opacity:.65}));
outline.visible=false;scene.add(outline);
const ghost=new THREE.Mesh(new THREE.BoxGeometry(1,1,1),new THREE.MeshBasicMaterial({color:0xffffff,transparent:true,opacity:.18,depthWrite:false}));
ghost.visible=false;scene.add(ghost);

/* ============================ first-person hand ============================ */
const handScene=new THREE.Scene(),handCam=new THREE.PerspectiveCamera(70,innerWidth/innerHeight,.01,10);
const hand=new THREE.Group();handScene.add(hand,new THREE.AmbientLight(0xffffff,1));
const arm=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.2,.2,.62)),new THREE.MeshBasicMaterial({color:0xd9a27c,vertexColors:true}));
arm.position.set(.06,-.16,.36);arm.rotation.x=.35;hand.add(arm);
const sleeve=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.23,.23,.3)),new THREE.MeshBasicMaterial({color:0x2f6fe0,vertexColors:true}));
sleeve.position.set(0,0,.22);arm.add(sleeve);
const heldGroup=new THREE.Group();hand.add(heldGroup);
const lighterBody=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.09,.17,.06)),new THREE.MeshBasicMaterial({color:0xb7bcc8,vertexColors:true}));
const flame=new THREE.Mesh(new THREE.ConeGeometry(.032,.11,10),new THREE.MeshBasicMaterial({color:0xffa22e,transparent:true,blending:THREE.AdditiveBlending,depthWrite:false}));
flame.position.y=.15;lighterBody.add(flame);
const launcherBody=new THREE.Group();{const tube=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.1,.1,.5)),new THREE.MeshBasicMaterial({color:0x6e7480,vertexColors:true}));
  const stripe=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.105,.105,.06)),new THREE.MeshBasicMaterial({color:0xd62c28,vertexColors:true}));stripe.position.z=-.18;
  const grip=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.06,.14,.07)),new THREE.MeshBasicMaterial({color:0x46342a,vertexColors:true}));grip.position.set(0,-.1,.1);
  launcherBody.add(tube,stripe,grip);launcherBody.position.set(-.02,.02,-.12)}
let heldKey='',swingT=1,equipT=0,bobPhase=0,bobAmp=0,swayX=0,swayY=0,landDip=0,stepY=0,swingCount=0;
function setHeld(id,sh){const k=id+'_'+sh;if(k===heldKey)return;heldKey=k;heldGroup.clear();
  if(id===LIGHTER)heldGroup.add(lighterBody);else if(id===LAUNCHER)heldGroup.add(launcherBody);
  else if(id>=EGG0&&id<EGG0+MOBS.length){const e=eggMesh(id-EGG0,.09);e.position.y=.02;heldGroup.add(e)}
  else if(MOD_ITEMS[id]){const m=modModel(id);if(id===CAR||id===JETPACK)m.scale.setScalar(.8);heldGroup.add(m)}
  else if(isSword(id)||isArmor(id)){const m=spriteMesh(itemTile(id));m.scale.setScalar(isSword(id)?.5:.36);m.rotation.set(0,1.25,isSword(id)?.35:0);if(isSword(id))m.position.y=.12;heldGroup.add(m)}
  else{const m=shapeMesh(id,sh,1);m.scale.setScalar(.3);m.rotation.set(.12,.75,0);heldGroup.add(m)}equipT=1}
// a flat item (swords, armour) cut out of its atlas tile
const spriteMat=new THREE.MeshBasicMaterial({map:tex,alphaTest:.5,side:THREE.DoubleSide});
function spriteMesh(tl){const g=new THREE.PlaneGeometry(1,1),uv=g.attributes.uv,c=tl%COLS,r=tl/COLS|0;
  for(let i=0;i<4;i++)uv.setXY(i,(c+uv.getX(i))/COLS,1-(r+1-uv.getY(i))/ROWS);return new THREE.Mesh(g,spriteMat)}
function swing(){swingT=0;swingCount=(swingCount+1)%1000}
function updateHand(dt,t){swingT=Math.min(1,swingT+dt*4.2);equipT=Math.max(0,equipT-dt*3.5);
  const k=Math.pow(.0005,dt);swayX*=k;swayY*=k;const s=Math.sin(swingT*Math.PI),e=equipT*equipT;
  hand.visible=S.hand&&view===0&&!driving;
  hand.position.set(Math.min(.42,.27*handCam.aspect)+Math.cos(bobPhase)*.03*bobAmp-swayX*.0018-s*.08,
    -.36+Math.abs(Math.sin(bobPhase))*.035*bobAmp+swayY*.0018-e*.5-s*.06-landDip*.35,-.7-s*.14);
  hand.rotation.set(-s*.95,-.32+s*.35,s*.28);
  if(heldKey.startsWith(LIGHTER+'_')){flame.scale.set(1+Math.sin(t*31)*.15,1+Math.sin(t*23)*.25,1);flame.material.opacity=.75+Math.sin(t*17)*.2}}

/* ============================ audio ============================ */
let ac=null,master=null,noiseBuf=null,lastBoomSnd=0;
function initAudio(){if(ac){if(ac.resume)ac.resume();return}try{ac=new (window.AudioContext||window.webkitAudioContext)();
  const comp=ac.createDynamicsCompressor();master=ac.createGain();master.gain.value=S.volume;master.connect(comp).connect(ac.destination);
  noiseBuf=ac.createBuffer(1,ac.sampleRate*2,ac.sampleRate);const d=noiseBuf.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1}catch(e){ac=null}}
function noise(type,f0,f1,vol,len){if(!ac||vol<=.002)return;const t=ac.currentTime,s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=ac.createGain();
  s.buffer=noiseBuf;f.type=type;f.frequency.setValueAtTime(f0,t);f.frequency.exponentialRampToValueAtTime(f1,t+len);
  g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.001,t+len);s.connect(f).connect(g).connect(master);s.start(t);s.stop(t+len+.05)}
function tone(type,f0,f1,vol,len){if(!ac||vol<=.002)return;const t=ac.currentTime,o=ac.createOscillator(),g=ac.createGain();o.type=type;
  o.frequency.setValueAtTime(f0,t);o.frequency.exponentialRampToValueAtTime(f1,t+len);g.gain.setValueAtTime(vol,t);g.gain.exponentialRampToValueAtTime(.001,t+len);
  o.connect(g).connect(master);o.start(t);o.stop(t+len+.05)}
function boomSound(r,dist){if(!ac)return;const t=ac.currentTime;if(t-lastBoomSnd<.06)return;lastBoomSnd=t;
  const v=Math.min(1,r/6)*Math.max(.05,1-dist/140);noise('lowpass',1400,60,v,1.2+r*.12);tone('sine',90,24,v*.9,.8+r*.04)}
let lastThud=0,lastTink=0;
const sfx={fuse:()=>noise('highpass',3000,6000,.07,.5),place:()=>tone('square',320,180,.04,.06),
  brk:()=>noise('bandpass',900,300,.12,.12),click:()=>tone('triangle',660,880,.05,.05),
  thud:v=>{if(!ac||ac.currentTime-lastThud<.03)return;lastThud=ac.currentTime;noise('lowpass',500,120,Math.min(.12,v),.15)},
  tink:()=>{if(!ac||ac.currentTime-lastTink<.05)return;lastTink=ac.currentTime;noise('highpass',5000,9000,.025,.05)},
  land:()=>noise('lowpass',400,100,.08,.12),launch:()=>{noise('bandpass',700,180,.2,.3);tone('sawtooth',220,70,.06,.25)},
  chat:()=>tone('sine',880,990,.04,.08)};

/* ============================ chips (sparks and small debris) ============================ */
const DN=1400,deb=new THREE.InstancedMesh(new THREE.BoxGeometry(1,1,1),new THREE.MeshBasicMaterial(),DN);
deb.instanceMatrix.setUsage(THREE.DynamicDrawUsage);deb.frustumCulled=false;scene.add(deb);
const dp=new Float32Array(DN*3),dv=new Float32Array(DN*3),dl=new Float32Array(DN),ds=new Float32Array(DN),dg=new Float32Array(DN);let dnext=0;
const dummy=new THREE.Object3D(),tcol=new THREE.Color(1,1,1);
function clearChips(){dummy.scale.setScalar(0);dummy.updateMatrix();for(let i=0;i<DN;i++){dl[i]=0;deb.setMatrixAt(i,dummy.matrix);deb.setColorAt(i,tcol)}deb.instanceMatrix.needsUpdate=true}
clearChips();
function spawnChip(x,y,z,vx,vy,vz,r,g,b,life,size,grav){const i=dnext;dnext=(dnext+1)%DN;
  dp[i*3]=x;dp[i*3+1]=y;dp[i*3+2]=z;dv[i*3]=vx;dv[i*3+1]=vy;dv[i*3+2]=vz;dl[i]=life;ds[i]=size;dg[i]=grav;
  tcol.setRGB(r,g,b);deb.setColorAt(i,tcol);deb.instanceColor.needsUpdate=true}
function chipsOf(x,y,z,id,n,spd,up){const a=tileAvg[B[id].t[1]];
  for(let k=0;k<n;k++){const j=.75+Math.random()*.4;spawnChip(x+(Math.random()-.5)*.8,y+(Math.random()-.5)*.8,z+(Math.random()-.5)*.8,
    (Math.random()-.5)*spd,Math.random()*spd*.6+up,(Math.random()-.5)*spd,a[0]*j,a[1]*j,a[2]*j,.6+Math.random()*.8,.09+Math.random()*.1,22)}}
function updateChips(dt){for(let i=0;i<DN;i++){if(dl[i]<=0)continue;dl[i]-=dt;const j=i*3;
  if(dl[i]<=0){dummy.scale.setScalar(0)}else{
    dv[j+1]-=dg[i]*dt;const nx=dp[j]+dv[j]*dt,ny=dp[j+1]+dv[j+1]*dt,nz=dp[j+2]+dv[j+2]*dt;
    if(dg[i]>0&&solidPt(nx,ny,nz)){dv[j]*=.5;dv[j+1]*=-.3;dv[j+2]*=.5}else{dp[j]=nx;dp[j+1]=ny;dp[j+2]=nz}
    dummy.scale.setScalar(ds[i]*Math.min(1,dl[i]*3));dummy.rotation.set(dl[i]*5+i,dl[i]*4,0)}
  dummy.position.set(dp[j],dp[j+1],dp[j+2]);dummy.updateMatrix();deb.setMatrixAt(i,dummy.matrix)}
  deb.instanceMatrix.needsUpdate=true}

/* ============================ pixels: blocks shattered into their texture pixels ============================ */
const PMAX=150000,BUDGETS=[15000,40000,80000,150000];
const pixMat=new THREE.MeshBasicMaterial({vertexColors:true});
const pix=new THREE.InstancedMesh(shadeGeo(new THREE.BoxGeometry(1,1,1)),pixMat,PMAX);
pix.instanceMatrix.setUsage(THREE.DynamicDrawUsage);pix.instanceColor=new THREE.InstancedBufferAttribute(new Float32Array(PMAX*3),3);
pix.instanceColor.setUsage(THREE.DynamicDrawUsage);pix.frustumCulled=false;pix.count=0;scene.add(pix);
const PM=pix.instanceMatrix.array,PCo=pix.instanceColor.array;
for(let i=0;i<PMAX;i++){PM.fill(0,i*16,i*16+16);PM[i*16+15]=1}
const pp=new Float32Array(PMAX*3),pv=new Float32Array(PMAX*3),pl=new Float32Array(PMAX),psz=new Float32Array(PMAX),prest=new Uint8Array(PMAX);
let pnext=0,phigh=0,pcolDirty=false,frameN=0;
const pixBudget=()=>BUDGETS[S.pixelAmount]||BUDGETS[1];
function solidPt(x,y,z){const bx=Math.floor(x),by=Math.floor(y),bz=Math.floor(z);if(by<0)return true;if(bx<0||bz<0||bx>=W||bz>=D||by>=H)return false;
  const i=bx+bz*W+by*W*D;if(!world[i]||PASS[world[i]])return false;const s=shapes[i];if(!s)return true;const b=SB[s],fx=x-bx,fy=y-by,fz=z-bz;
  return fx>=b[0]&&fx<=b[3]&&fy>=b[1]&&fy<=b[4]&&fz>=b[2]&&fz<=b[5]}
function spawnPix(x,y,z,vx,vy,vz,r,g,b,size,life){const bud=pixBudget();if(pnext>=bud)pnext=0;const i=pnext++;if(i>=phigh)phigh=i+1;
  const j=i*3;pp[j]=x;pp[j+1]=y;pp[j+2]=z;pv[j]=vx;pv[j+1]=vy;pv[j+2]=vz;pl[i]=life;psz[i]=size;prest[i]=0;PCo[j]=r;PCo[j+1]=g;PCo[j+2]=b;pcolDirty=true}
// colour of the texture pixel on face fi at block-local point (lx,ly,lz)
function texel(id,fi,lx,ly,lz){const tl=B[id].t[FACES[fi].f],uv=uvOf(fi,lx,ly,lz),X=(tl%COLS)*TS+clamp(Math.floor(uv[0]*TS),0,TS-1),
  Y=((tl/COLS)|0)*TS+clamp(Math.floor((1-uv[1])*TS),0,TS-1),o=(Y*AW+X)*4;return o}
// burst one block into pixels. o = blast origin (or null for a hand break), power = blast radius
function shatter(bx,by,bz,id,sh,o,power,maxN){const n=S.pixelSize,bb=SB[sh],cell=1/n,full=6*n*n,want=Math.min(maxN,full),b=B[id];
  const cx=bx+(bb[0]+bb[3])/2,cy=by+(bb[1]+bb[4])/2,cz=bz+(bb[2]+bb[5])/2;
  let dx=0,dy=0,dz=0,sp=0;if(o){dx=cx-o[0];dy=cy-o[1];dz=cz-o[2];const l=Math.hypot(dx,dy,dz)||1;sp=power*2.6*Math.max(.25,1-l/(power+2))/l;dx*=sp;dy*=sp;dz*=sp}
  const emit=(fi,a,c)=>{const F=FACES[fi],ax=F.a,lo=[bb[0],bb[1],bb[2]],hi=[bb[3],bb[4],bb[5]],p=[0,0,0],t1=(ax+1)%3,t2=(ax+2)%3;
    p[ax]=F.d[ax]<0?lo[ax]+cell*.5:hi[ax]-cell*.5;p[t1]=lo[t1]+(hi[t1]-lo[t1])*a;p[t2]=lo[t2]+(hi[t2]-lo[t2])*c;
    const k=texel(id,fi,p[0],p[1],p[2]);if(atlasData[k+3]<120)return;const s=(b.glow?1:F.s)/255;
    const ox=p[0]-.5,oy=p[1]-.5,oz=p[2]-.5,j=o?.7+Math.random()*.6:1;
    spawnPix(bx+p[0],by+p[1],bz+p[2],
      o?dx*j+ox*3+(Math.random()-.5)*3:ox*4+(Math.random()-.5)*1.5,
      o?dy*j+oy*3+3+Math.random()*5:oy*3+2+Math.random()*2.5,
      o?dz*j+oz*3+(Math.random()-.5)*3:oz*4+(Math.random()-.5)*1.5,
      atlasData[k]*s,atlasData[k+1]*s,atlasData[k+2]*s,cell*(.9+Math.random()*.25),o?5+Math.random()*4:3+Math.random()*2)};
  if(want>=full){for(let fi=0;fi<6;fi++)for(let a=0;a<n;a++)for(let c=0;c<n;c++)emit(fi,(a+.5)/n,(c+.5)/n)}
  else for(let k=0;k<want;k++)emit((Math.random()*6)|0,(((Math.random()*n)|0)+.5)/n,(((Math.random()*n)|0)+.5)/n)}
function updatePix(dt){if(!phigh)return;frameN++;const g=26*dt;let last=-1;
  for(let i=0;i<phigh;i++){const o=i*16;
    if(pl[i]<=0){if(PM[o]!==0)PM[o]=PM[o+5]=PM[o+10]=0;continue}
    pl[i]-=dt;last=i;const j=i*3,hs=psz[i]*.5;let x=pp[j],y=pp[j+1],z=pp[j+2];
    if(prest[i]){if((i+frameN)%10===0&&!solidPt(x,y-hs-.02,z))prest[i]=0}
    else{let vx=pv[j],vy=pv[j+1]-g,vz=pv[j+2];const ny=y+vy*dt;
      if(solidPt(x,ny-hs,z)){if(vy<-4){vy*=-.3;vx*=.65;vz*=.65}else{vy=0;vx*=.45;vz*=.45;if(vx*vx+vz*vz<.04)prest[i]=1}}else y=ny;
      const nx=x+vx*dt;if(solidPt(nx,y,z))vx*=-.3;else x=nx;
      const nz=z+vz*dt;if(solidPt(x,y,nz))vz*=-.3;else z=nz;
      if(y<-12)pl[i]=0;pp[j]=x;pp[j+1]=y;pp[j+2]=z;pv[j]=vx;pv[j+1]=vy;pv[j+2]=vz}
    const s=pl[i]<=0?0:psz[i]*(pl[i]<.7?pl[i]/.7:1);PM[o]=PM[o+5]=PM[o+10]=s;PM[o+12]=x;PM[o+13]=y;PM[o+14]=z}
  if(last<0){phigh=0;pnext=0}else if(last+1<phigh&&pnext<=last+1)phigh=last+1;
  pix.count=phigh;pix.instanceMatrix.updateRange.offset=0;pix.instanceMatrix.updateRange.count=phigh*16;pix.instanceMatrix.needsUpdate=true;
  if(pcolDirty){pix.instanceColor.updateRange.offset=0;pix.instanceColor.updateRange.count=phigh*3;pix.instanceColor.needsUpdate=true;pcolDirty=false}}
function clearPix(){for(let i=0;i<phigh;i++){pl[i]=0;PM[i*16]=PM[i*16+5]=PM[i*16+10]=0}phigh=0;pnext=0;pix.count=0}

/* ============================ smoke, fireballs, shock rings ============================ */
const puff=document.createElement('canvas');puff.width=puff.height=64;{const g=puff.getContext('2d'),gr=g.createRadialGradient(32,32,2,32,32,31);
  gr.addColorStop(0,'rgba(255,255,255,1)');gr.addColorStop(.5,'rgba(255,255,255,.55)');gr.addColorStop(1,'rgba(255,255,255,0)');g.fillStyle=gr;g.fillRect(0,0,64,64)}
const puffTex=new THREE.CanvasTexture(puff);
const smokes=[];for(let i=0;i<220;i++){const s=new THREE.Sprite(new THREE.SpriteMaterial({map:puffTex,transparent:true,depthWrite:false,opacity:0}));s.visible=false;scene.add(s);smokes.push({s,on:false,t:0})}
let snext=0;
function spawnSmoke(x,y,z,size,life,vy,shade){const p=smokes[snext];snext=(snext+1)%smokes.length;
  p.on=true;p.t=0;p.life=life;p.size=size;p.vy=vy;p.dx=(Math.random()-.5)*.6;p.dz=(Math.random()-.5)*.6;p.s.position.set(x,y,z);
  p.shade=shade;p.s.material.rotation=Math.random()*6;p.s.visible=true}
function updateSmoke(dt){for(const p of smokes){if(!p.on)continue;p.t+=dt;const k=p.t/p.life;if(k>=1){p.on=false;p.s.visible=false;continue}
  p.s.scale.setScalar(p.size*(.5+k*1.4));p.s.material.opacity=(k<.08?k/.08:1-k)*.6;p.s.material.color.setScalar(p.shade*light);
  p.s.position.x+=p.dx*dt;p.s.position.z+=p.dz*dt;p.s.position.y+=p.vy*dt*(1-k*.6)}}
const fireGeo=new THREE.SphereGeometry(1,18,12),fires=[];
function fireball(x,y,z,r,life=.6){let f=fires.find(f=>!f.on);
  if(!f){if(fires.length<28){f={m:new THREE.Mesh(fireGeo,new THREE.MeshBasicMaterial({transparent:true,blending:THREE.AdditiveBlending,depthWrite:false,fog:false}))};scene.add(f.m);fires.push(f)}else f=fires[(Math.random()*fires.length)|0]}
  f.on=true;f.t=0;f.r=r;f.life=life;f.m.position.set(x,y,z);f.m.visible=true}
const ringGeo=new THREE.RingGeometry(.85,1,48),rings=[];
for(let i=0;i<8;i++){const m=new THREE.Mesh(ringGeo,new THREE.MeshBasicMaterial({color:0xfff1c8,transparent:true,side:THREE.DoubleSide,depthWrite:false}));
  m.rotation.x=-Math.PI/2;m.visible=false;scene.add(m);rings.push({m,on:false,t:0,r:1})}
let rnext=0;function ring(x,y,z,r){const g=rings[rnext];rnext=(rnext+1)%rings.length;g.on=true;g.t=0;g.r=r;g.m.position.set(x,y,z);g.m.visible=true}
function updateFire(dt){for(const f of fires){if(!f.on)continue;f.t+=dt;const k=f.t/f.life;if(k>=1){f.on=false;f.m.visible=false;continue}
  f.m.scale.setScalar(f.r*(.35+k*.95));f.m.material.opacity=(1-k)*.9;f.m.material.color.setRGB(1,.9-.55*k,.45-.45*k)}
  for(const g of rings){if(!g.on)continue;g.t+=dt;const k=g.t/.45;if(k>=1){g.on=false;g.m.visible=false;continue}
    g.m.scale.setScalar(g.r*(.4+k*2.8));g.m.material.opacity=(1-k)*.7}}

/* ============================ collision, raycast ============================ */
// true if the box overlaps any block (walls: the world edge counts as solid)
function boxSolid(x0,y0,z0,x1,y1,z1,walls){
  for(let by=Math.floor(y0);by<=Math.floor(y1);by++)for(let bz=Math.floor(z0);bz<=Math.floor(z1);bz++)for(let bx=Math.floor(x0);bx<=Math.floor(x1);bx++){
    if(by<0)return true;if(bx<0||bz<0||bx>=W||bz>=D){if(walls)return true;continue}if(by>=H)continue;
    const i=bx+bz*W+by*W*D;if(!world[i]||PASS[world[i]])continue;const b=SB[shapes[i]];
    if(x0<bx+b[3]&&x1>bx+b[0]&&y0<by+b[4]&&y1>by+b[1]&&z0<bz+b[5]&&z1>bz+b[2])return true}return false}
const collides=(x,y,z)=>boxSolid(x-.3,y,z-.3,x+.3,y+1.8,z+.3,true);
const boxHit=(x,y,z,h)=>boxSolid(x-h,y-h,z-h,x+h,y+h,z+h,false);
function hitsPlayer(x,y,z,sh){const b=SB[sh||0];
  if(x+b[3]>P.x-.3&&x+b[0]<P.x+.3&&z+b[5]>P.z-.3&&z+b[2]<P.z+.3&&y+b[4]>P.y&&y+b[1]<P.y+1.8)return true;
  for(const r of remotes.values())if(r.vis&&x+b[3]>r.x-.3&&x+b[0]<r.x+.3&&z+b[5]>r.z-.3&&z+b[2]<r.z+.3&&y+b[4]>r.y&&y+b[1]<r.y+1.8)return true;return false}
const _d=new THREE.Vector3();
const EYE=new THREE.Vector3(),LOOK=new THREE.Vector3(0,0,-1);
function raycast(max,o,d){if(!o){o=EYE;d=LOOK}
  let x=Math.floor(o.x),y=Math.floor(o.y),z=Math.floor(o.z);
  const sx=Math.sign(d.x),sy=Math.sign(d.y),sz=Math.sign(d.z);
  const tdx=sx?1/Math.abs(d.x):Infinity,tdy=sy?1/Math.abs(d.y):Infinity,tdz=sz?1/Math.abs(d.z):Infinity;
  let tx=sx>0?(x+1-o.x)*tdx:sx<0?(o.x-x)*tdx:Infinity,ty=sy>0?(y+1-o.y)*tdy:sy<0?(o.y-y)*tdy:Infinity,tz=sz>0?(z+1-o.z)*tdz:sz<0?(o.z-z)*tdz:Infinity;
  let nx=0,ny=0,nz=0,t=0;const O=[o.x,o.y,o.z],Dd=[d.x,d.y,d.z];
  while(t<=max){const id=get(x,y,z);
    if(id&&y>=0&&id!==WATER){const s=shp(x,y,z);
      if(!s)return {x,y,z,nx,ny,nz,id,t,hx:o.x+d.x*t,hy:o.y+d.y*t,hz:o.z+d.z*t};
      const b=SB[s],lo=[x+b[0],y+b[1],z+b[2]],hi=[x+b[3],y+b[4],z+b[5]];let t0=-Infinity,t1=Infinity,ax=-1,ok=true;
      for(let k=0;k<3;k++){if(Math.abs(Dd[k])<1e-9){if(O[k]<lo[k]||O[k]>hi[k]){ok=false;break}continue}
        let ta=(lo[k]-O[k])/Dd[k],tb=(hi[k]-O[k])/Dd[k];if(ta>tb){const q=ta;ta=tb;tb=q}if(ta>t0){t0=ta;ax=k}if(tb<t1)t1=tb}
      if(ok&&t0<=t1&&t1>=0&&t0<=max){const n=[0,0,0];if(ax>=0&&t0>=0)n[ax]=-Math.sign(Dd[ax]);else{n[0]=nx;n[1]=ny;n[2]=nz}const tt=Math.max(0,t0);
        return {x,y,z,nx:n[0],ny:n[1],nz:n[2],id,t:tt,hx:o.x+d.x*tt,hy:o.y+d.y*tt,hz:o.z+d.z*tt}}}
    if(tx<ty&&tx<tz){x+=sx;t=tx;tx+=tdx;nx=-sx;ny=nz=0}else if(ty<tz){y+=sy;t=ty;ty+=tdy;ny=-sy;nx=nz=0}else{z+=sz;t=tz;tz+=tdz;nz=-sz;nx=ny=0}}
  return null}

/* ============================ player, edits and undo ============================ */
const P={x:C+.5,y:FLAT+1,z:C+6.5,vx:0,vy:0,vz:0,yaw:0,pitch:-.12,fly:false,ground:false};
const vOf=i=>world[i]|(shapes[i]<<8);
function begin(){cur=new Map();undo.push(cur);if(undo.length>80)undo.shift()}
function end(){if(cur&&cur.size===0){const i=undo.lastIndexOf(cur);if(i>=0)undo.splice(i,1)}cur=null}
function setBlock(x,y,z,id,act=cur,sh=0){if(!inb(x,y,z))return;const i=idx(x,y,z),old=vOf(i),nv=id?(id|(sh<<8)):0;if(old===nv)return;
  if(act&&!act.has(i))act.set(i,old);const oid=old&255;if((oid===FRAME||oid===STAND)&&id!==oid){const k=dkey(x,y,z);if(deco.has(k)){deco.delete(k);dropDecoMesh(k)}}
  world[i]=id;shapes[i]=id?sh:0;markDirty(x,z);if(room)outSets.set(i,nv);if(inf)infEdited.add(ckey(x>>4,z>>4));
  if(!id){fallQ.push([x,y+1,z,act]);if(!moving){queueSupport(i,act);if(S.water)wakeWater(x,y,z,act)}}
  else{if(B[id].falls)fallQ.push([x,y,z,act]);if(id===WATER&&S.water)flowQ.push([i,act])}}
// sand and gravel drop when the block under them goes
const fallQ=[];
function updateFalls(){let n=0;while(fallQ.length&&n++<300){const [x,y,z,act]=fallQ.shift(),id=get(x,y,z);
  if(!id||!B[id].falls||shp(x,y,z)||get(x,y-1,z)||y<1)continue;setBlock(x,y,z,0,act);
  const m=shapeMesh(id,0,.98);m.position.set(x+.5,y+.5,z+.5);scene.add(m);
  flyers.push({m,x:x+.5,y:y+.5,z:z+.5,vx:0,vy:0,vz:0,id,sh:0,act,wx:0,wy:0,wz:0,life:30,b:2,fall:1})}}
function doUndo(){if(!undo.length){tip('Nothing to undo');return}
  const a=undo.pop();for(const [i,old] of a){world[i]=old&255;shapes[i]=old>>8;markDirty(i%W,(i/W|0)%D);if(room)outSets.set(i,old)}
  for(let k=lit.length-1;k>=0;k--)if(lit[k].act===a)removeLit(k);
  for(let k=flyers.length-1;k>=0;k--)if(flyers[k].act===a)removeFlyer(k);
  if(a===lastBoomAct)lastBoomAct=null;let n=0;while(collides(P.x,P.y,P.z)&&n++<64)P.y+=1;
  tip(`Undone: ${a.size.toLocaleString()} block${a.size===1?'':'s'} restored`);sfx.click()}
const snap90=a=>Math.round(a/(Math.PI/2))*(Math.PI/2);
function canEdit(){if(room&&room.d&&room.d.lock&&!room.host){tip('The host has locked building in this room');return false}return true}

/* ============================ physics: collapsing buildings and flowing water ============================ */
// when a block goes, every piece next to it is flood-checked: a piece with no path to the ground falls as one
const NB6=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]],SUPLIM=4000;
const supQ=[],supSet=new Set(),falling=[],inFall=new Set();let moving=false;
const solidAt=i=>{const id=world[i];return id&&!PASS[id]&&!inFall.has(i)};
function queueSupport(i,act){if(!S.physics||moving||supSet.has(i))return;supSet.add(i);supQ.push([i,act])}
function updateSupport(){if(!supQ.length)return;let budget=50000;const known=new Set(),WD=W*D;
  while(supQ.length&&budget>0){const [s,act]=supQ.shift();supSet.delete(s);const sx=s%W,sz=(s/W|0)%D,sy=(s/WD)|0;
    for(const [dx,dy,dz] of NB6){const x=sx+dx,y=sy+dy,z=sz+dz;if(!inb(x,y,z))continue;const i=idx(x,y,z);if(!solidAt(i)||known.has(i))continue;
      const seen=new Set([i]),list=[i];let ok=false;
      for(let k=0;k<list.length;k++){const j=list[k];if(j<WD||B[world[j]].hard||known.has(j)||list.length>SUPLIM){ok=true;break}
        const jx=j%W,jz=(j/W|0)%D,jy=(j/WD)|0;
        for(const [ex,ey,ez] of NB6){const x2=jx+ex,y2=jy+ey,z2=jz+ez;if(!inb(x2,y2,z2))continue;const n=idx(x2,y2,z2);if(seen.has(n)||!solidAt(n))continue;seen.add(n);list.push(n)}}
      budget-=list.length;if(ok)for(const j of list)known.add(j);else startFall(list,act)}}}
function startFall(list,act){list.sort((a,b)=>a-b);for(const j of list)inFall.add(j);
  falling.push({cells:list,set:new Set(list),v:0,acc:0,fell:0,act:act&&undo.includes(act)?act:null,wait:0});
  sfx.thud(Math.min(.5,list.length/400))}
// 0 landed, 1 moved, 2 resting on the player or an animal for now
function stepDown(c){const WD=W*D;
  for(const j of c.cells){if(j<WD)return 0;const b=j-WD;if(c.set.has(b))continue;const id=world[b];if(id&&!PASS[id])return 0}
  for(const j of c.cells){const b=j-WD;if(c.set.has(b))continue;if(hitsPlayer(b%W,(b/WD)|0,(b/W|0)%D,shapes[j]))return 2}
  moving=true;const vals=c.cells.map(j=>[world[j],shapes[j]]);
  for(const j of c.cells){inFall.delete(j);setBlock(j%W,(j/WD)|0,(j/W|0)%D,0,c.act)}
  c.cells=c.cells.map(j=>j-WD);c.set=new Set(c.cells);
  c.cells.forEach((j,k)=>{inFall.add(j);setBlock(j%W,(j/WD)|0,(j/W|0)%D,vals[k][0],c.act,vals[k][1])});moving=false;c.fell++;
  // animals underneath get squashed
  for(let k=mobs.length-1;k>=0;k--){const m=mobs[k];if(c.set.has(idx(Math.floor(m.x),Math.floor(m.y+.4),Math.floor(m.z))))popMob(m,[m.x,m.y+2,m.z],4)}
  return 1}
function landFall(c){for(const j of c.cells)inFall.delete(j);const WD=W*D,n=c.cells.length;if(c.fell<2)return;
  const bottom=c.cells.filter(j=>j>=WD&&!c.set.has(j-WD));const hard=Math.min(1,c.fell/12);
  sfx.thud(Math.min(1,.25+n/300*hard));
  for(let k=0;k<Math.min(24,bottom.length);k++){const j=bottom[(Math.random()*bottom.length)|0];spawnSmoke(j%W+.5,((j/WD)|0)+.2,(j/W|0)%D+.5,1+hard,1.4,.5,.8)}
  // a hard landing breaks the glass and leaves at the bottom
  if(c.fell>=5){moving=true;for(const j of bottom){const id=world[j];if(!B[id]||!(B[id].glass||B[id].soft))continue;const x=j%W,y=(j/WD)|0,z=(j/W|0)%D,sh=shapes[j];
    setBlock(x,y,z,0,c.act);if(S.pixels)shatter(x,y,z,id,sh,[x+.5,y-1,z+.5],2,40);else chipsOf(x+.5,y+.5,z+.5,id,4,3,1)}moving=false}
  const d=Math.hypot(P.x-c.cells[0]%W,P.z-(c.cells[0]/W|0)%D);if(S.shake&&mode!=='title'&&d<30)shake=Math.min(1.2,shake+n/600*hard*(1-d/30))}
function updateFalling(dt){for(let k=falling.length-1;k>=0;k--){const c=falling[k];
  c.v=Math.min(c.v+25*dt,30);c.acc+=c.v*dt;let steps=0;
  while(c.acc>=1&&steps<3){c.acc-=1;steps++;const r=stepDown(c);
    if(r===0){landFall(c);falling.splice(k,1);break}
    if(r===2){c.v=0;c.acc=0;if((c.wait+=dt)>20){landFall(c);falling.splice(k,1)}break}}
}}
// water: flows down, then spreads up to 4 blocks sideways (sources like the sea never run out)
const flowQ=[],wlev=new Map();let flowT=0;
function wakeWater(x,y,z,act){for(const [dx,dy,dz] of NB6){if(dy<0)continue;const X=x+dx,Y=y+dy,Z=z+dz;if(inb(X,Y,Z)&&world[idx(X,Y,Z)]===WATER)flowQ.push([idx(X,Y,Z),act])}}
function updateWater(dt){if(!flowQ.length||(flowT-=dt)>0)return;flowT=.18;const WD=W*D,batch=flowQ.splice(0,500);const free=i=>!world[i];
  for(const [i,act] of batch){if(world[i]!==WATER)continue;const lv=wlev.get(i)||0,x=i%W,y=(i/WD)|0,z=(i/W|0)%D;
    if(y>0&&free(i-WD)){wlev.set(i-WD,1);setBlock(x,y-1,z,WATER,act);continue}
    if(y>0&&world[i-WD]===WATER&&wlev.has(i-WD))continue;
    if(lv>=4)continue;
    for(const [dx,,dz] of [[1,0,0],[-1,0,0],[0,0,1],[0,0,-1]]){const X=x+dx,Z=z+dz;if(!inb(X,y,Z))continue;const n=idx(X,y,Z);if(!free(n))continue;
      wlev.set(n,lv+1);setBlock(X,y,Z,WATER,act)}}
  if(batch.length)sfx.thud(.02)}
function clearPhysics(){supQ.length=0;supSet.clear();falling.length=0;inFall.clear();flowQ.length=0;wlev.clear()}
/* ============================ lit TNT ============================ */
const lit=[];const MAXLIT=400;const flashGeo=new THREE.BoxGeometry(1.01,1.01,1.01);
const fx2=v=>Math.round(v*100)/100;
function spawnLit(x,y,z,id,fuse,vx=0,vy=0,vz=0,act=null,spin=0,remote=false){if(lit.length>=MAXLIT)return null;
  const m=new THREE.Mesh(blockGeo(id),blockMat),f=new THREE.Mesh(flashGeo,new THREE.MeshBasicMaterial({color:0xffffff,transparent:true,opacity:0,depthWrite:false}));
  m.add(f);m.position.set(x,y,z);scene.add(m);
  const e={m,f,x,y,z,vx,vy,vz,id,fuse,act,remote,sx:(Math.random()-.5)*spin,sz:(Math.random()-.5)*spin};lit.push(e);
  if(room&&!remote)outFx.push(['L',fx2(x),fx2(y),fx2(z),id,fx2(fuse),fx2(vx),fx2(vy),fx2(vz)].join(','));return e}
function removeLit(k){const e=lit[k];scene.remove(e.m);e.f.material.dispose();lit.splice(k,1)}
function chainAct(){const t=now();if(lastBoomAct&&undo[undo.length-1]===lastBoomAct&&t-lastBoomT<2){cur=lastBoomAct}else{begin();lastBoomAct=cur}lastBoomT=t}
function ignite(x,y,z){const id=get(x,y,z);if(!B[id]||!B[id].tnt)return false;if(!canEdit())return true;chainAct();setBlock(x,y,z,0);
  spawnLit(x+.5,y+.5,z+.5,id,B[id].tnt.fuse,0,3,0,cur);lastBoomT=now()+B[id].tnt.fuse;cur=null;sfx.fuse();return true}
function updateLit(dt){const boom=[];
  for(let k=lit.length-1;k>=0;k--){const e=lit[k];e.fuse-=dt;e.vy=Math.max(e.vy-25*dt,-40);let gr=false;
    e.x+=e.vx*dt;if(boxHit(e.x,e.y,e.z,.49)){e.x-=e.vx*dt;e.vx*=-.3}
    e.y+=e.vy*dt;if(boxHit(e.x,e.y,e.z,.49)){e.y-=e.vy*dt;if(e.vy<0)gr=true;e.vy=0}
    e.z+=e.vz*dt;if(boxHit(e.x,e.y,e.z,.49)){e.z-=e.vz*dt;e.vz*=-.3}
    const r=e.m.rotation;
    if(gr){const f=Math.pow(.01,dt);e.vx*=f;e.vz*=f;e.sx*=f;e.sz*=f;const q=Math.min(1,dt*12);r.x+=(snap90(r.x)-r.x)*q;r.z+=(snap90(r.z)-r.z)*q}
    else{r.x+=e.sx*dt;r.z+=e.sz*dt}
    if(e.y<-20){removeLit(k);continue}
    e.m.position.set(e.x,e.y,e.z);
    e.f.material.opacity=((e.fuse*(e.fuse<1?10:4))%1)<.5?.6:0;
    e.m.scale.setScalar(e.fuse<.35?1+(.35-e.fuse)*.7:1+Math.sin(e.fuse*14)*.015);
    if(Math.random()<dt*26)spawnChip(e.x+(Math.random()-.5)*.2,e.y+.55,e.z+(Math.random()-.5)*.2,(Math.random()-.5)*1.6,1.5+Math.random()*2.5,(Math.random()-.5)*1.6,1,.7+Math.random()*.3,.15,.25+Math.random()*.25,.05+Math.random()*.04,7);
    if(Math.random()<dt*3)spawnSmoke(e.x,e.y+.8,e.z,.6,1.6,.9,.8);
    if(e.fuse<=0){if(e.remote){if(e.fuse<-1.5)removeLit(k)}else if(boom.length<6){boom.push(e);removeLit(k)}}}
  for(const e of boom){if(B[e.id].tnt.hole)spawnHole(e.x,e.y,e.z,false);else explode(e.x,e.y,e.z,e.id)}}

/* ============================ flying blocks ============================ */
const flyers=[];const MAXFLY=360;
function spawnFlyer(x,y,z,id,sh,vx,vy,vz,act){if(flyers.length>=MAXFLY)return false;
  const m=shapeMesh(id,sh,.98);m.position.set(x,y,z);scene.add(m);
  flyers.push({m,x,y,z,vx,vy,vz,id,sh,act,wx:(Math.random()-.5)*14,wy:(Math.random()-.5)*10,wz:(Math.random()-.5)*14,life:8,b:0});return true}
function removeFlyer(k){scene.remove(flyers[k].m);flyers.splice(k,1)}
function settle(f){let placed=false;
  if(f.fall){const bx=Math.floor(f.x),bz=Math.floor(f.z);let by=Math.floor(f.y),n=0;while(get(bx,by,bz)&&n++<4)by++;
    if(inb(bx,by,bz)&&!get(bx,by,bz)){setBlock(bx,by,bz,f.id,f.act&&undo.includes(f.act)?f.act:null,0);sfx.thud(.08);return}}
  if(S.rubble&&!B[f.id].soft&&f.act&&undo.includes(f.act)){const bx=Math.floor(f.x),bz=Math.floor(f.z);let by=Math.floor(f.y),n=0;
    while(get(bx,by,bz)&&n++<4)by++;
    if(inb(bx,by,bz)&&!get(bx,by,bz)&&!hitsPlayer(bx,by,bz,f.sh)&&get(bx,by-1,bz)){setBlock(bx,by,bz,f.id,f.act,f.sh);placed=true}}
  if(!placed){if(S.pixels)shatter(Math.floor(f.x),Math.floor(f.y),Math.floor(f.z),f.id,f.sh,null,0,250);else chipsOf(f.x,f.y,f.z,f.id,6,3,1)}
  spawnSmoke(f.x,f.y-.3,f.z,.9,1.1,.4,.85)}
function updateFlyers(dt){for(let k=flyers.length-1;k>=0;k--){const f=flyers[k];f.life-=dt;
  f.vy=Math.max(f.vy-25*dt,-45);const drag=Math.pow(.7,dt);f.vx*=drag;f.vz*=drag;
  f.x+=f.vx*dt;if(boxHit(f.x,f.y,f.z,.42)){f.x-=f.vx*dt;f.vx*=-.35;f.wy*=.6}
  f.z+=f.vz*dt;if(boxHit(f.x,f.y,f.z,.42)){f.z-=f.vz*dt;f.vz*=-.35;f.wy*=.6}
  f.y+=f.vy*dt;
  if(boxHit(f.x,f.y,f.z,.42)){f.y-=f.vy*dt;
    if(f.vy<0){const imp=-f.vy;sfx.thud(imp/120);
      if(imp>7&&f.b<2){f.vy=imp*.32;f.vx*=.55;f.vz*=.55;f.wx*=.5;f.wz*=.5;f.b++;chipsOf(f.x,f.y-.4,f.z,f.id,2,2,1)}
      else{settle(f);removeFlyer(k);continue}}
    else f.vy=0}
  if(f.y<-15||f.life<=0){if(f.life<=0)settle(f);removeFlyer(k);continue}
  f.m.position.set(f.x,f.y,f.z);f.m.rotation.x+=f.wx*dt;f.m.rotation.y+=f.wy*dt;f.m.rotation.z+=f.wz*dt}}

/* ============================ explosions ============================ */
let shake=0,flashV=0;
// what happens to the blocks a blast removed: pixels, flying blocks or chips
function debris(cells,x,y,z,r,act,remote){const n=cells.length;if(!n)return;
  if(S.pixels){const per=Math.max(6,Math.floor(pixBudget()*.85/n));let fl=S.rubble&&!remote?Math.min(40,Math.ceil(n*.08)):0;
    for(const c of cells){const [bx,by,bz,id,sh]=c;
      if(fl>0&&!B[id].glass&&Math.random()<.12){const ex=bx+.5-x,ey=by+.5-y,ez=bz+.5-z,l=Math.hypot(ex,ey,ez)||1,sp=r*2.3*(.55+Math.random()*.6);
        if(spawnFlyer(bx+.5,by+.5,bz+.5,id,sh,ex/l*sp,Math.max(ey/l,0)*sp*.7+5+Math.random()*7,ez/l*sp,act)){fl--;continue}}
      shatter(bx,by,bz,id,sh,[x,y,z],r,per)}return}
  const pf=Math.min(1,130/n),pc=Math.min(.7,110/n);
  for(const [bx,by,bz,id,sh,d] of cells){const cx=bx+.5,cy=by+.5,cz=bz+.5,ex=cx-x,ey=cy-y,ez=cz-z,l=Math.hypot(ex,ey,ez)||1;
    if(!B[id].glass&&Math.random()<pf){const sp=r*2.3*(1-d/(r+1)*.5)*(.55+Math.random()*.6);
      if(spawnFlyer(cx,cy,cz,id,sh,ex/l*sp+(Math.random()-.5)*2,Math.max(ey/l,0)*sp*.7+5+Math.random()*7,ez/l*sp+(Math.random()-.5)*2,remote?null:act))continue}
    if(B[id].glass||Math.random()<pc){const a=tileAvg[B[id].t[1]],sp=6+Math.random()*10;
      spawnChip(cx,cy,cz,ex/l*sp+(Math.random()-.5)*4,ey/l*sp+4+Math.random()*5,ez/l*sp+(Math.random()-.5)*4,a[0],a[1],a[2],1.2+Math.random()*1.4,.16+Math.random()*.12,24)}}}
// Freeze and Forest TNT change blocks instead of destroying them
function softBlast(x,y,z,id){const T0=B[id].tnt,r=T0.r,ri=Math.ceil(r),fx=Math.floor(x),fy=Math.floor(y),fz=Math.floor(z);chainAct();const act=cur;
  if(T0.freeze){const ICY={[WATER]:ICE,[GRASS]:SNOW,[DIRT]:SNOW,[LEAVES]:ICE,[BLEAVES]:ICE,[CLEAVES]:ICE,[MAGMA]:OBSIDIAN,[SAND]:SANDSTONE,[MOSS]:SNOW};
    for(let dy=-ri;dy<=ri;dy++)for(let dz=-ri;dz<=ri;dz++)for(let dx=-ri;dx<=ri;dx++){if(Math.hypot(dx,dy,dz)>r-Math.random())continue;
      const bx=fx+dx,by=fy+dy,bz=fz+dz,b=get(bx,by,bz),to=ICY[b];if(to)setBlock(bx,by,bz,to,act,b===WATER?0:shp(bx,by,bz))}
    // lit TNT caught in the cold goes out and drops back as a block
    for(let k=lit.length-1;k>=0;k--){const e=lit[k];if(e.remote||Math.hypot(e.x-x,e.y-y,e.z-z)>r*1.3)continue;const bx=Math.floor(e.x),by=Math.floor(e.y),bz=Math.floor(e.z);
      if(inb(bx,by,bz)&&!get(bx,by,bz)&&B[e.id].tnt.fuse>0)setBlock(bx,by,bz,e.id,act);removeLit(k)}
    for(const m of mobs)if(Math.hypot(m.x-x,m.z-z)<r){m.vx=m.vz=0;m.flee=0;m.frozen=3}}
  else{// forest: grass spreads, trees and flowers sprout
    const pick=()=>{const k=Math.random();return k<.2?[CHERRY,CLEAVES]:k<.5?[BIRCH,BLEAVES]:[LOG,LEAVES]};
    for(let dz=-ri;dz<=ri;dz++)for(let dx=-ri;dx<=ri;dx++){const d=Math.hypot(dx,dz);if(d>r)continue;const bx=fx+dx,bz=fz+dz;
      let by=Math.min(H-2,fy+ri);while(by>fy-ri&&(!get(bx,by,bz)||PASS[get(bx,by,bz)]||B[get(bx,by,bz)].soft))by--;
      const top=get(bx,by,bz);if(!top||get(bx,by+1,bz))continue;
      if(top===DIRT||top===SAND||top===SNOW||top===STONE||top===GRAVEL)setBlock(bx,by,bz,GRASS,act);else if(top!==GRASS)continue;
      const k=Math.random();
      if(k<.07&&d>1.5){const [lg,lv]=pick(),th=4+(Math.random()*2|0);
        for(let ly=-2;ly<=1;ly++)for(let lz=-2;lz<=2;lz++)for(let lx=-2;lx<=2;lx++){if(Math.abs(lx)+Math.abs(lz)+Math.max(0,ly)>3)continue;
          const tx=bx+lx,ty=by+th+ly,tz=bz+lz;if(inb(tx,ty,tz)&&!get(tx,ty,tz))setBlock(tx,ty,tz,lv,act)}
        for(let ty=1;ty<=th;ty++)setBlock(bx,by+ty,bz,lg,act)}
      else if(k<.3)setBlock(bx,by+1,bz,Math.random()<.5?FLOWER_R:FLOWER_Y,act,40)}}
  if(room)outFx.push(['X',fx2(x),fx2(y),fx2(z),id].join(','));blastFx(x,y,z,id);cur=null}
// light, sound, smoke and push: shared by local and remote blasts
function blastFx(x,y,z,id){const T0=B[id].tnt,r=T0.r;
  if(T0.freeze||T0.forest){const c=T0.freeze?[.8,.93,1]:[.45,.85,.35];
    for(let i=0;i<60;i++){const a=Math.random()*6.283,b=Math.random()*1.4,s=4+Math.random()*8;spawnChip(x,y,z,Math.cos(a)*Math.cos(b)*s,Math.sin(b)*s+2,Math.sin(a)*Math.cos(b)*s,c[0],c[1],c[2],1+Math.random(),.08+Math.random()*.08,T0.freeze?3:6)}
    for(let i=0;i<8;i++)spawnSmoke(x+(Math.random()-.5)*r,y+Math.random()*2,z+(Math.random()-.5)*r,r*.7,2+Math.random()*2,.6,T0.freeze?1:.9);
    ring(x,Math.floor(y)+.05,z,r);flashV=Math.min(.5,flashV+.3);
    if(ac){if(T0.freeze){noise('highpass',6000,1500,.25,1.1);tone('sine',1400,500,.08,.9)}else{tone('triangle',330,660,.08,.5);tone('sine',495,990,.06,.7);noise('bandpass',900,2400,.08,.6)}}return}
  if(T0.lift){const px=P.x-x,pz=P.z-z;if(inGame&&Math.hypot(px,P.y-y,pz)<r*2.2){P.vy=Math.max(P.vy,16);P.ground=false;if(P.fly)P.fly=false}
    for(const m of mobs)if(Math.hypot(m.x-x,m.y-y,m.z-z)<r*2){m.vy=14;m.ground=false;m.air=1}}
  for(let i=0;i<24;i++){const a=Math.random()*6.283,b=Math.random()*1.5,s=8+Math.random()*12;
    spawnChip(x,y,z,Math.cos(a)*Math.cos(b)*s,Math.sin(b)*s+2,Math.sin(a)*Math.cos(b)*s,1,.45+Math.random()*.4,.08,.5+Math.random()*.6,.07+Math.random()*.06,9)}
  for(let i=0;i<5+r*1.5;i++)spawnSmoke(x+(Math.random()-.5)*r*.9,y+(Math.random()-.2)*r*.5,z+(Math.random()-.5)*r*.9,r*.8+Math.random()*r*.6,2.6+Math.random()*2.4,.7+Math.random()*1.2,.28+Math.random()*.3);
  if(T0.nuke){for(let i=0;i<40;i++){const h=i/40;spawnSmoke(x+(Math.random()-.5)*4,y+h*34,z+(Math.random()-.5)*4,6+h*4,7+Math.random()*3,1.5,.35+h*.4)}
    for(let i=0;i<26;i++){const a=Math.random()*6.283,rr=6+Math.random()*12;spawnSmoke(x+Math.cos(a)*rr,y+34+Math.random()*6,z+Math.sin(a)*rr,12+Math.random()*8,8+Math.random()*3,.8,.75)}
    fireball(x,y,z,r*1.2,1.4);fireball(x,y+8,z,r*.8,1.8);fireball(x,y+20,z,r*.6,2.2)}
  ring(x,Math.floor(y)+.05,z,r);fireball(x,y,z,r);blastMobs(x,y,z,r);blastCars(x,y,z,r);
  const px=P.x-x,py=P.y+.9-y,pz=P.z-z,pd=Math.hypot(px,py,pz)||.1;
  if(inGame&&pd<r*2.2){const f=(1-pd/(r*2.2))*r*4.5;P.vx+=px/pd*f;P.vy+=py/pd*f+f*.5;P.vz+=pz/pd*f;if(P.fly&&f>4)P.fly=false}
  if(S.shake&&mode!=='title')shake=Math.min(T0.nuke?3:1.6,shake+r/(1+pd/8)*.35);flashV=Math.min(T0.nuke?1:.7,flashV+r/(6+pd*.6));boomSound(r,pd)}
function explode(x,y,z,id){const T0=B[id].tnt,r=T0.r,ri=Math.ceil(r+1),fx=Math.floor(x),fy=Math.floor(y),fz=Math.floor(z);
  if(T0.freeze||T0.forest){softBlast(x,y,z,id);return}
  chainAct();const act=cur,cells=[];
  const take=(bx,by,bz,d)=>{if(!inb(bx,by,bz))return;const i=idx(bx,by,bz),bid=world[i];if(!bid||B[bid].hard)return;if(bid===WATER){setBlock(bx,by,bz,0);return}const sh=shapes[i];setBlock(bx,by,bz,0);
    if(B[bid].tnt){const l=d||1;spawnLit(bx+.5,by+.5,bz+.5,bid,.35+Math.random()*.6,(bx+.5-x)/l*7,5+Math.random()*4,(bz+.5-z)/l*7,act,12)}
    else cells.push([bx,by,bz,bid,sh,d])};
  for(let dy=-ri;dy<=ri;dy++)for(let dz=-ri;dz<=ri;dz++)for(let dx=-ri;dx<=ri;dx++){
    const bx=fx+dx,by=fy+dy,bz=fz+dz,d=Math.hypot(bx+.5-x,by+.5-y,bz+.5-z);if(d>r-Math.random()*1.3)continue;take(bx,by,bz,d)}
  if(T0.drill)for(let by=fy-1;by>Math.max(0,fy-26);by--)for(let dz=-2;dz<=2;dz++)for(let dx=-2;dx<=2;dx++){if(dx*dx+dz*dz>5.5)continue;take(fx+dx,by,fz+dz,Math.hypot(dx,by-fy,dz))}
  blasted+=cells.length;
  if(room)outFx.push(['X',fx2(x),fx2(y),fx2(z),id].join(','));
  if(T0.lift){// everything goes up, slowly spinning, then rains back down
    let n=0;for(const [bx,by,bz,bid,sh] of cells){if(!B[bid].glass&&n<120&&spawnFlyer(bx+.5,by+.5,bz+.5,bid,sh,(bx+.5-x)*.6+(Math.random()-.5),14+Math.random()*12,(bz+.5-z)*.6+(Math.random()-.5),act)){n++;continue}
      chipsOf(bx+.5,by+.5,bz+.5,bid,3,2,6)}}
  else debris(cells,x,y,z,r,act,false);
  if(T0.lava)for(const [bx,by,bz] of cells){const below=get(bx,by-1,bz);if(below&&!B[below].tnt&&!B[below].hard&&!PASS[below]&&!get(bx,by,bz)&&Math.random()<.55)setBlock(bx,by-1,bz,MAGMA,act)}
  if(T0.cluster)for(let i=0;i<8;i++){const a=i/8*Math.PI*2;spawnLit(x,y+.6,z,TNT,1.1+Math.random()*.9,Math.cos(a)*(5+Math.random()*4),10+Math.random()*5,Math.sin(a)*(5+Math.random()*4),act,10)}
  for(const e of lit){const ex=e.x-x,ey=e.y-y,ez=e.z-z,d=Math.hypot(ex,ey,ez);if(d<.01||d>r*2)continue;
    const f=(1-d/(r*2))*r*3;e.vx+=ex/d*f;e.vy+=ey/d*f+f*.4;e.vz+=ez/d*f;e.sx+=(Math.random()-.5)*f;e.sz+=(Math.random()-.5)*f;if(d<r&&!e.remote)e.fuse=Math.min(e.fuse,.3+Math.random()*.5)}
  for(const f of flyers){const ex=f.x-x,ey=f.y-y,ez=f.z-z,d=Math.hypot(ex,ey,ez);if(d<.01||d>r*2.2)continue;
    const k=(1-d/(r*2.2))*r*2.5;f.vx+=ex/d*k;f.vy+=ey/d*k+k*.3;f.vz+=ez/d*k}
  for(let i=0;i<phigh;i++){if(pl[i]<=0)continue;const j=i*3,ex=pp[j]-x,ey=pp[j+1]-y,ez=pp[j+2]-z,d=Math.hypot(ex,ey,ez);if(d<.01||d>r*2)continue;
    const k=(1-d/(r*2))*r*3;pv[j]+=ex/d*k;pv[j+1]+=ey/d*k+k*.5;pv[j+2]+=ez/d*k;prest[i]=0}
  blastFx(x,y,z,id);cur=null}
function clearEntities(){clearMobs();clearMods();clearPhysics();fallQ.length=0;while(lit.length)removeLit(lit.length-1);while(flyers.length)removeFlyer(flyers.length-1);clearChips();clearPix();
  for(const p of smokes){p.on=false;p.s.visible=false}for(const f of fires){f.on=false;f.m.visible=false}}

/* ============================ skins ============================ */
// palette slots used by the face painter: 0 skin 1 hair 2 eyes 3 white 4 mouth 5 dark 6 blush 7 shirt
const SKIN_PARTS=[['skin','Skin'],['hair','Hair'],['eyes','Eyes'],['shirt','Shirt'],['pants','Pants'],['shoes','Shoes']];
const HAIR_STYLES=['Short hair','Long hair','No hair','Cap'];
const SKIN_DEF={skin:'d9a27c',hair:'5a3a22',eyes:'2b3a7a',shirt:'2f6fe0',pants:'2b3550',shoes:'3a3a40',style:0,
  face:'11111111'+'11111111'+'00000000'+'03200230'+'00000000'+'00044000'+'00000000'+'00000000'};
const SKIN_RE=/^([0-9a-f]{6},){6}[0-3],[0-7]{64}$/;
const encSkin=k=>[k.skin,k.hair,k.eyes,k.shirt,k.pants,k.shoes,k.style,k.face].join(',');
function decSkin(s){if(typeof s!=='string'||!SKIN_RE.test(s))return null;const a=s.split(',');
  return {skin:a[0],hair:a[1],eyes:a[2],shirt:a[3],pants:a[4],shoes:a[5],style:+a[6],face:a[7]}}
let SK={...SKIN_DEF};try{const k=decSkin(localStorage.getItem('build:skin'));if(k)SK=k}catch(e){}
function saveSkin(){try{localStorage.setItem('build:skin',encSkin(SK))}catch(e){}}
const palOf=k=>['#'+k.skin,'#'+k.hair,'#'+k.eyes,'#ffffff','#9a5a44','#1d1d22','#e88a7a','#'+k.shirt];
function randomSkin(){const hx=(h,s,l)=>'#'+new THREE.Color().setHSL(h,s,l).getHexString();const r=Math.random;
  const skins=['f1c7a5','d9a27c','b97a52','8d5a3b','5e3a24','f6d9c4'];
  return {...SKIN_DEF,skin:skins[(r()*skins.length)|0],hair:hx(r(),.5,.12+r()*.5).slice(1),eyes:hx(r(),.6,.3).slice(1),
    shirt:hx(r(),.65,.35+r()*.3).slice(1),pants:hx(r(),.35,.15+r()*.3).slice(1),shoes:hx(r(),.2,.1+r()*.2).slice(1),style:(r()*4)|0}}
function hueSkin(key){const h=hash(String(key).split('').reduce((a,c)=>a*31+c.charCodeAt(0)|0,7),3),hx=(h,s,l)=>new THREE.Color().setHSL(h,s,l).getHexString();
  return {...SKIN_DEF,shirt:hx(h,.62,.5),pants:hx((h+.5)%1,.35,.28)}}
function faceTexture(k){const c=document.createElement('canvas');c.width=c.height=8;const g=c.getContext('2d'),pal=palOf(k);
  for(let i=0;i<64;i++){g.fillStyle=pal[+k.face[i]];g.fillRect(i%8,i>>3,1,1)}
  const t=new THREE.CanvasTexture(c);t.magFilter=t.minFilter=THREE.NearestFilter;return t}

/* ============================ player avatars ============================ */
function nameTag(text){const c=document.createElement('canvas');c.width=256;c.height=64;const g=c.getContext('2d');g.font='600 30px Rubik,sans-serif';
  const w=Math.min(250,g.measureText(text).width+24);g.fillStyle='rgba(0,0,0,.5)';g.fillRect((256-w)/2,8,w,46);g.fillStyle='#fff';g.textAlign='center';g.textBaseline='middle';g.fillText(text,128,32,236);
  const s=new THREE.Sprite(new THREE.SpriteMaterial({map:new THREE.CanvasTexture(c),depthTest:false,transparent:true}));s.scale.set(1.6,.4,1);s.renderOrder=10;return s}
function makeAvatar(name,key,sk,parent=scene,img=null){const k=sk||hueSkin(key),g=new THREE.Group(),mats=[];
  const mat=c=>{const m=new THREE.MeshBasicMaterial({color:'#'+c,vertexColors:true});mats.push(m);return m};
  const box=(w,h,d,m,x,y,z,p)=>{const o=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),m);o.position.set(x,y,z);(p||g).add(o);return o};
  const piv=(x,y,z)=>{const p=new THREE.Group();p.position.set(x,y,z);g.add(p);return p};
  const legL=piv(-.125,.75,0),legR=piv(.125,.75,0),armL=piv(-.37,1.45,0),armR=piv(.37,1.45,0),head=piv(0,1.5,0);
  if(img){// uploaded 64 × 64 skin image
    const tex=new THREE.CanvasTexture(img);tex.magFilter=tex.minFilter=THREE.NearestFilter;
    const im=new THREE.MeshBasicMaterial({map:tex,vertexColors:true,transparent:true,alphaTest:.5});mats.push(im);
    const sb=(w,h,d,spec,x,y,z,p)=>{const o=skinBox(w,h,d,spec,im);o.position.set(x,y,z);p.add(o)};
    sb(.24,.75,.24,SKL.legL,0,-.375,0,legL);sb(.24,.75,.24,SKL.legR,0,-.375,0,legR);sb(.5,.75,.26,SKL.body,0,1.125,0,g);
    sb(.22,.75,.22,SKL.armL,0,-.32,0,armL);sb(.22,.75,.22,SKL.armR,0,-.32,0,armR);sb(.46,.46,.46,SKL.head,0,.23,0,head);
    // overlay layer, slightly bigger, only where the skin has pixels there
    const ov=(w,h,d,spec,x,y,z,p,k)=>{if(hasPixels(img,spec))sb(w*k,h*k,d*k,spec,x,y,z,p)};
    ov(.46,.46,.46,SKO.head,0,.23,0,head,1.12);ov(.5,.75,.26,SKO.body,0,1.125,0,g,1.06);ov(.22,.75,.22,SKO.armL,0,-.32,0,armL,1.1);
    ov(.22,.75,.22,SKO.armR,0,-.32,0,armR,1.1);ov(.24,.75,.24,SKO.legL,0,-.375,0,legL,1.08);ov(.24,.75,.24,SKO.legR,0,-.375,0,legR,1.08);
    const held=new THREE.Group();held.position.set(0,-.66,-.12);armR.add(held);
    const tag=name?nameTag(name):null;if(tag){tag.position.y=2.2;g.add(tag)}g.scale.setScalar(.92);parent.add(g);
    return {g,legL,legR,armL,armR,head,held,tag,name,mats,face:tex,heldKey:'',phase:0,sw:0,swT:1}}
  for(const l of [legL,legR]){box(.24,.6,.24,mat(k.pants),0,-.3,0,l);box(.25,.15,.27,mat(k.shoes),0,-.675,-.01,l)}
  box(.5,.75,.26,mat(k.shirt),0,1.125,0);
  for(const a of [armL,armR]){box(.22,.36,.22,mat(k.shirt),0,-.15,0,a);box(.21,.38,.21,mat(k.skin),0,-.5,0,a)}
  const sm=new THREE.MeshBasicMaterial({color:'#'+k.skin}),hm=new THREE.MeshBasicMaterial({color:'#'+k.hair}),ft=faceTexture(k);mats.push(sm,hm);
  const back=k.style===2?sm:hm,top=k.style===2?sm:hm;
  const hd=new THREE.Mesh(new THREE.BoxGeometry(.46,.46,.46),[sm,sm,top,sm,back,new THREE.MeshBasicMaterial({map:ft})]);hd.position.y=.23;head.add(hd);
  const hb=(w,h,d,x,y,z)=>{const o=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),mat(k.hair));o.position.set(x,y,z);head.add(o)};
  if(k.style===0){hb(.5,.08,.5,0,.5,0);hb(.5,.24,.06,0,.36,.25)}
  else if(k.style===1){hb(.5,.08,.5,0,.5,0);hb(.5,.62,.07,0,.18,.26);hb(.06,.36,.44,-.255,.3,.02);hb(.06,.36,.44,.255,.3,.02)}
  else if(k.style===3){hb(.5,.14,.5,0,.52,0);hb(.5,.04,.22,0,.47,-.34)}
  const held=new THREE.Group();held.position.set(0,-.66,-.12);armR.add(held);
  const tag=name?nameTag(name):null;if(tag){tag.position.y=2.2;g.add(tag)}g.scale.setScalar(.92);parent.add(g);
  return {g,legL,legR,armL,armR,head,held,tag,name,mats,face:ft,heldKey:'',phase:0,sw:0,swT:1}}
function setAvatarHeld(a,id){const k=String(id);if(a.heldKey===k)return;a.heldKey=k;a.held.clear();
  if(id>0&&id<B.length&&B[id]){const m=new THREE.Mesh(blockGeo(id,.28),blockMat);a.held.add(m)}
  else if(isSword(id)||isArmor(id)){const m=spriteMesh(itemTile(id));m.scale.setScalar(isSword(id)?.7:.4);m.rotation.set(isSword(id)?-.9:0,Math.PI/2,0);if(isSword(id))m.position.set(0,.05,-.22);a.held.add(m)}
  else if(id===LIGHTER||id===LAUNCHER){
    const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.08,.08,.3)),new THREE.MeshBasicMaterial({color:id===LIGHTER?0xb7bcc8:0x6e7480,vertexColors:true}));a.held.add(m)}
  else if(id>=EGG0&&id<EGG0+MOBS.length)a.held.add(eggMesh(id-EGG0,.07));
  else if(MOD_ITEMS[id]){const m=modModel(id);m.scale.setScalar(.9);a.held.add(m)}}
function animAvatar(a,dt,speed,pitch,fly){const amt=fly?.15:Math.min(1,speed/5);a.phase+=dt*speed*1.7;const s=Math.sin(a.phase)*.75*amt;
  a.legL.rotation.x=s;a.legR.rotation.x=-s;a.armL.rotation.x=-s*.8;a.swT=Math.min(1,a.swT+dt*4);
  a.armR.rotation.x=s*.8-Math.sin(a.swT*Math.PI)*1.4-(a.heldKey&&a.heldKey!=='0'?.35:0);a.head.rotation.x=clamp(pitch,-1.2,1.2)}
function disposeAvatar(a){a.g.parent&&a.g.parent.remove(a.g);if(a.tag){a.tag.material.map.dispose();a.tag.material.dispose()}a.face.dispose();
  a.g.traverse(o=>{if(o.isMesh&&o.geometry)o.geometry.dispose()});for(const m of a.mats)m.dispose()}
let selfAv=null;
function applySkinToHand(){let a='#'+SK.skin,s='#'+SK.shirt;
  if(SKI){const r=skRects(SKL.armR);a=avgColor(SKI,r[5][0],r[5][1]+8,r[5][2],4)||a;s=avgColor(SKI,r[5][0],r[5][1],r[5][2],4)||s}
  arm.material.color.set(a);sleeve.material.color.set(s)}

/* ============================ mobs ============================ */
// Four original critters. Each is built from boxes, so it can burst into its own pixels.
const MOBS=[
  {name:'Boar',w:.38,h:.85,speed:1.7,legs:[1,-1,-1,1],egg:['#8a5a3c','#3a2416']},
  {name:'Duck',w:.22,h:.62,speed:1.4,legs:[1,-1],egg:['#f4f1e6','#2e7d4f']},
  {name:'Fluff',w:.38,h:.8,speed:1.9,hop:1,legs:[1,-1],egg:['#f2a7d4','#ffffff']},
  {name:'Mossling',w:.3,h:.75,speed:1.1,legs:[1,-1,-1,1],egg:['#7d8670','#6fcf4a']},
  {name:'Villager',w:.28,h:1.85,speed:1.25,legs:[1,-1],egg:['#7a5a3a','#e8c07a'],talk:1},
  {name:'Security villager',w:.3,h:1.9,speed:1.9,legs:[1,-1],egg:['#2c3e66','#c9ccd4'],hp:12},
  {name:'Rift wraith',w:.28,h:1.75,speed:2.3,legs:[1,-1],egg:['#eef0f6','#8a6cc8'],hp:6}];
const FLUFF_COLS=['#f2a7d4','#a7d8f2','#f2e6a7','#b8f2a7','#d4a7f2','#f2c0a7','#ffffff','#a7f2e4'];
const mobs=[],puppets=new Map(),RED=new THREE.Color(1,.15,.1);
function buildMob(t,c){const g=new THREE.Group(),parts=[],legs=[],wings=[];let head=null;
  const box=(par,w,h,d,col,x,y,z)=>{const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),new THREE.MeshBasicMaterial({color:col,vertexColors:true}));
    m.position.set(x,y,z);par.add(m);parts.push({m,w,h,d,col:new THREE.Color(col)});return m};
  const piv=(par,x,y,z)=>{const p=new THREE.Group();p.position.set(x,y,z);par.add(p);return p};
  if(t===0){box(g,.7,.5,1,'#8a5a3c',0,.6,0);box(g,.14,.08,.8,'#4a2c1a',0,.88,.05);
    head=piv(g,0,.62,-.5);box(head,.5,.44,.42,'#8a5a3c',0,.05,-.15);box(head,.3,.2,.1,'#d8907a',0,-.03,-.4);
    box(head,.05,.13,.05,'#f4efe2',-.13,-.12,-.38);box(head,.05,.13,.05,'#f4efe2',.13,-.12,-.38);
    box(head,.07,.07,.02,'#111111',-.13,.13,-.37);box(head,.07,.07,.02,'#111111',.13,.13,-.37);
    box(head,.1,.12,.06,'#6a4028',-.17,.3,-.08);box(head,.1,.12,.06,'#6a4028',.17,.3,-.08);
    for(const [x,z] of [[-.2,-.3],[.2,-.3],[-.2,.32],[.2,.32]]){const l=piv(g,x,.38,z);box(l,.17,.38,.17,'#6a4028',0,-.19,0);legs.push(l)}}
  else if(t===1){for(const x of [-.08,.08]){const l=piv(g,x,.28,.04);box(l,.05,.28,.05,'#f39c28',0,-.14,0);box(l,.1,.03,.14,'#f39c28',0,-.27,-.04);legs.push(l)}
    box(g,.36,.3,.52,'#f4f1e6',0,.43,0);box(g,.2,.1,.14,'#f4f1e6',0,.55,.3);
    head=piv(g,0,.62,-.2);box(head,.24,.26,.24,'#2e7d4f',0,.13,-.04);box(head,.26,.04,.26,'#ffffff',0,0,-.04);
    box(head,.14,.06,.16,'#f39c28',0,.08,-.22);box(head,.04,.04,.02,'#111111',-.08,.17,-.165);box(head,.04,.04,.02,'#111111',.08,.17,-.165);
    for(const x of [-.19,.19]){const w=piv(g,x,.55,0);box(w,.05,.2,.36,'#e8e2d0',0,-.08,0);wings.push(w)}}
  else if(t===2){box(g,.74,.64,.74,c,0,.44,0);box(g,.12,.22,.12,c,0,.85,0);
    for(const x of [-.16,.16]){box(g,.18,.2,.02,'#ffffff',x,.52,-.375);box(g,.09,.1,.02,'#222222',x,.5,-.385)}
    box(g,.12,.04,.02,'#a04060',0,.34,-.375);
    const dk='#'+new THREE.Color(c).multiplyScalar(.75).getHexString();
    for(const x of [-.2,.2]){const l=piv(g,x,.12,-.02);box(l,.18,.12,.24,dk,0,-.06,0);legs.push(l)}}
  else if(t===4){const robe=new THREE.Color(c).multiplyScalar(.62).getHexString(),dark=new THREE.Color(c).multiplyScalar(.4).getHexString(),skins=['#e2b48c','#c98e66','#a06a48','#7a4e34'],sk=skins[FLUFF_COLS.indexOf(c)%4];
    for(const x of [-.1,.1]){const l=piv(g,x,.7,0);box(l,.18,.7,.2,'#'+dark,0,-.35,0);legs.push(l)}
    box(g,.44,.72,.28,'#'+robe,0,1.06,0);box(g,.46,.08,.3,'#5a3a22',0,.82,0);box(g,.5,.2,.2,'#'+robe,0,1.12,-.2);box(g,.14,.14,.12,sk,0,1.12,-.31);
    head=piv(g,0,1.42,0);box(head,.4,.4,.4,sk,0,.2,0);box(head,.07,.06,.02,'#ffffff',-.09,.24,-.205);box(head,.07,.06,.02,'#ffffff',.09,.24,-.205);
    box(head,.035,.05,.02,'#222222',-.09,.24,-.212);box(head,.035,.05,.02,'#222222',.09,.24,-.212);box(head,.12,.03,.02,'#7a3a2a',0,.1,-.205);
    box(head,.42,.08,.42,'#5a3a22',0,.42,0);if(FLUFF_COLS.indexOf(c)%2)box(head,.6,.04,.6,'#d8b060',0,.47,0),box(head,.36,.12,.36,'#d8b060',0,.53,0);else box(head,.32,.1,.06,'#d8d0c0',0,.02,-.21)}
  else if(t===5){// security villager: navy uniform, iron helmet, sword
    for(const x of [-.1,.1]){const l=piv(g,x,.7,0);box(l,.18,.7,.2,'#1e2a48',0,-.35,0);box(l,.2,.14,.24,'#3a3a40',0,-.64,-.01);legs.push(l)}
    box(g,.48,.74,.3,'#2c3e66',0,1.07,0);box(g,.5,.08,.32,'#c9a640',0,.84,0);box(g,.3,.16,.02,'#c9ccd4',0,1.22,-.16);
    box(g,.52,.18,.22,'#2c3e66',0,1.13,-.2);box(g,.14,.14,.12,'#c98e66',0,1.13,-.32);
    const arm=piv(g,.3,1.32,0);box(arm,.14,.5,.14,'#2c3e66',0,-.22,0);box(arm,.05,.7,.05,'#e2e4ea',0,-.35,-.38).rotation.x=1.4;box(arm,.2,.05,.06,'#c9a640',0,-.45,-.08);
    head=piv(g,0,1.44,0);box(head,.4,.4,.4,'#c98e66',0,.2,0);box(head,.07,.06,.02,'#ffffff',-.09,.22,-.205);box(head,.07,.06,.02,'#ffffff',.09,.22,-.205);
    box(head,.035,.05,.02,'#222222',-.09,.22,-.212);box(head,.035,.05,.02,'#222222',.09,.22,-.212);box(head,.46,.2,.46,'#c9ccd4',0,.42,0);box(head,.1,.12,.1,'#b03030',0,.58,0)}
  else if(t===6){// Rift wraith: a pale robed shape with violet eyes
    for(const x of [-.1,.1]){const l=piv(g,x,.62,0);box(l,.16,.62,.16,'#c8cad6',0,-.31,0);legs.push(l)}
    box(g,.46,.8,.3,'#eef0f6',0,1.0,0);box(g,.56,.22,.36,'#d8dae6',0,.66,0);for(const x of [-.32,.32])box(g,.1,.66,.1,'#d8dae6',x,1.05,-.12);
    head=piv(g,0,1.38,0);box(head,.42,.42,.42,'#f6f7fb',0,.21,0);box(head,.1,.06,.02,'#9a6cff',-.09,.22,-.215);box(head,.1,.06,.02,'#9a6cff',.09,.22,-.215);
    box(head,.48,.16,.48,'#dcdfea',0,.44,0)}
  else{box(g,.56,.5,.56,'#7d8670',0,.5,0);box(g,.58,.12,.58,'#4f8f3a',0,.78,0);box(g,.06,.22,.24,'#6fcf4a',0,.94,0);
    box(g,.1,.06,.02,'#ffe36b',-.13,.56,-.285);box(g,.1,.06,.02,'#ffe36b',.13,.56,-.285);
    for(const [x,z] of [[-.15,-.15],[.15,-.15],[-.15,.15],[.15,.15]]){const l=piv(g,x,.25,z);box(l,.14,.25,.14,'#5b6350',0,-.125,0);legs.push(l)}}
  return {g,parts,legs,wings,head}}
function disposeModel(b){b.g.parent&&b.g.parent.remove(b.g);for(const p of b.parts){p.m.geometry.dispose();p.m.material.dispose()}}
function eggMesh(t,r){const g=new THREE.Group(),e=new THREE.Mesh(new THREE.SphereGeometry(r,14,10),new THREE.MeshBasicMaterial({color:MOBS[t].egg[0]}));e.scale.y=1.3;g.add(e);
  for(let i=0;i<5;i++){const s=new THREE.Mesh(new THREE.SphereGeometry(r*.22,6,5),new THREE.MeshBasicMaterial({color:MOBS[t].egg[1]}));const a=i*2.4,b=(i/5-.4)*1.6;
    s.position.set(Math.cos(a)*Math.cos(b)*r*.95,Math.sin(b)*r*1.2,Math.sin(a)*Math.cos(b)*r*.95);g.add(s)}return g}
function spawnMob(t,x,y,z,col){if(mobs.length>=60){tip('Too many animals: 60 at most');return null}
  const c=col==null?(Math.random()*8)|0:clamp(col|0,0,7),b=buildMob(t,FLUFF_COLS[c]);b.g.position.set(x,y,z);scene.add(b.g);
  const m={...b,t,col:c,x,y,z,vx:0,vy:0,vz:0,yaw:Math.random()*6.283,ty:Math.random()*6.283,timer:.5+Math.random()*2,walk:false,hp:3,hurt:0,flee:0,
    air:0,sx:0,sz:0,rx:0,rz:0,phase:0,ground:false,id:Math.random().toString(36).slice(2,7)};m.hp=MOBS[t].hp||3;
  mobs.push(m);return m}
function removeMob(m){disposeModel(m);const i=mobs.indexOf(m);if(i>=0)mobs.splice(i,1)}
function clearMobs(){while(mobs.length)removeMob(mobs[mobs.length-1])}
// burst a mob model into pixels (or chips when pixel explosions are off)
function burstParts(b,o,power){b.g.updateMatrixWorld(true);const v=new THREE.Vector3(),q=new THREE.Vector3();b.g.getWorldPosition(q);
  const tot=b.parts.reduce((a,p)=>a+p.w*p.h*p.d,0)||1,budget=Math.min(2500,pixBudget()*.15),ps=Math.max(1/S.pixelSize,.035);
  for(const p of b.parts){p.m.getWorldPosition(v);const n=S.pixels?Math.max(4,Math.round(budget*p.w*p.h*p.d/tot)):2;
    for(let k=0;k<n;k++){const x=v.x+(Math.random()-.5)*p.w,y=v.y+(Math.random()-.5)*p.h,z=v.z+(Math.random()-.5)*p.d;
      let dx=x-q.x,dy=y-q.y-.3,dz=z-q.z,s=3+Math.random()*3;if(o){dx=x-o[0];dy=y-o[1];dz=z-o[2];s+=power*1.6}
      const L=Math.hypot(dx,dy,dz)||1,j=.8+Math.random()*.4;
      if(S.pixels)spawnPix(x,y,z,dx/L*s+(Math.random()-.5)*2,dy/L*s+3+Math.random()*3,dz/L*s+(Math.random()-.5)*2,p.col.r*j,p.col.g*j,p.col.b*j,ps*(.9+Math.random()*.3),4+Math.random()*3);
      else spawnChip(x,y,z,dx/L*s,dy/L*s+3,dz/L*s,p.col.r,p.col.g,p.col.b,1+Math.random(),.08+Math.random()*.06,20)}}}
function popMob(m,o,power){if(m.t===4&&modOn('villagers'))lastWords(m);burstParts(m,o,power||0);spawnSmoke(m.x,m.y+.5,m.z,1.2,1.2,.6,.95);tone('square',520,90,.06,.18);noise('bandpass',1800,400,.08,.15);
  if(room)outFx.push(['M',fx2(m.x),fx2(m.y),fx2(m.z),m.t,m.col].join(','));removeMob(m)}
function hurtMob(m,dir,dmg=1){if(m.t===4&&m.hp>1&&modOn('villagers'))speak(m,'hurt',true);m.hp-=dmg;m.hurt=.35;m.vx+=dir.x*6;m.vz+=dir.z*6;m.vy=5;m.ground=false;
  if(m.t<5){m.flee=3;m.walk=true;m.ty=Math.atan2(-dir.x,-dir.z)}
  tone('triangle',300+m.t*90,160,.06,.12);if(m.hp<=0)popMob(m,null,0)}
function blastMobs(x,y,z,r){for(const m of mobs.slice()){const dx=m.x-x,dy=m.y+.4-y,dz=m.z-z,d=Math.hypot(dx,dy,dz)||.1;if(d>r*2.4)continue;
  if(d<r*.7){popMob(m,[x,y,z],r);continue}
  const f=(1-d/(r*2.4))*r*4;m.vx+=dx/d*f;m.vy+=dy/d*f+f*.6;m.vz+=dz/d*f;m.ground=false;m.air=1;m.sx=(Math.random()-.5)*f*2;m.sz=(Math.random()-.5)*f*2;
  m.flee=4;m.walk=true;m.ty=Math.atan2(-dx,-dz);m.hurt=.35;m.hp--;if(m.t===4&&m.hp>0)speak(m,'fly',true)}
  for(const m of mobs)if(m.t===4&&Math.hypot(m.x-x,m.z-z)<r*6)speak(m,'boom')}
function rayMob(max,o=EYE,d=LOOK){let best=null;const O=[o.x,o.y,o.z],Dd=[d.x,d.y,d.z];
  for(const m of mobs){const w=MOBS[m.t].w+.08,lo=[m.x-w,m.y,m.z-w],hi=[m.x+w,m.y+MOBS[m.t].h,m.z+w];let t0=0,t1=max,ok=true;
    for(let k=0;k<3&&ok;k++){if(Math.abs(Dd[k])<1e-9){if(O[k]<lo[k]||O[k]>hi[k])ok=false;continue}
      let a=(lo[k]-O[k])/Dd[k],b=(hi[k]-O[k])/Dd[k];if(a>b){const q=a;a=b;b=q}t0=Math.max(t0,a);t1=Math.min(t1,b);if(t0>t1)ok=false}
    if(ok&&(!best||t0<best.t))best={m,t:t0}}return best}
const wrapA=a=>((a+Math.PI)%(2*Math.PI)+2*Math.PI)%(2*Math.PI)-Math.PI;
function tintModel(b,hurt){for(const p of b.parts){p.m.material.color.copy(p.col);if(hurt>0)p.m.material.color.lerp(RED,Math.min(1,hurt/.35)*.7);p.m.material.color.multiplyScalar(light)}}
function animModel(b,dt,hs,airborne,t){b.phase+=dt*hs*5;const L=MOBS[b.t].legs,sw=Math.min(1,hs/1.5)*.65;
  b.legs.forEach((l,i)=>{l.rotation.x=Math.sin(b.phase)*sw*(L[i]||1)});
  b.wings.forEach((w,i)=>{w.rotation.z=(i?-1:1)*(airborne?.4+Math.sin(t*28)*.7:.05)});
  if(MOBS[b.t].hop)b.g.scale.set(1,1+clamp((b.vy||0)*.025,-.15,.18),1)}
function updateMobs(dt,t){updateGhosts(dt);for(const m of mobs.slice()){const T_=MOBS[m.t],w=T_.w,h=T_.h,sol=(x,y,z)=>boxSolid(x-w,y,z-w,x+w,y+h,z+w,true);
  m.timer-=dt;if(m.flee>0)m.flee-=dt;if(m.hurt>0)m.hurt-=dt;
  m.rush=0;if(m.t===4)villagerTick(m,dt);else if(m.t===5)guardTick(m,dt);else if(m.t===6)wraithTick(m,dt);
  if(m.frozen>0){m.frozen-=dt;m.walk=false;m.flee=0;m.rush=0;m.timer=Math.max(m.timer,.2)}// iced by Freeze TNT
  if(m.timer<=0&&m.ground&&!m.air){if(m.flee<=0){m.walk=Math.random()<.6;m.ty=Math.random()*6.283;if(m.hx!=null&&Math.hypot(m.hx-m.x,m.hz-m.z)>8){m.walk=true;m.ty=Math.atan2(-(m.hx-m.x),-(m.hz-m.z))}}m.timer=m.walk?2+Math.random()*4:1.5+Math.random()*3}
  if(m.ground&&!m.air){if(m.walk||m.flee>0){const sp=T_.speed*(m.flee>0?2.2:m.rush?1.6:1);m.yaw+=wrapA(m.ty-m.yaw)*Math.min(1,dt*5);
      const tx=-Math.sin(m.yaw)*sp,tz=-Math.cos(m.yaw)*sp,k=Math.min(1,dt*8);m.vx+=(tx-m.vx)*k;m.vz+=(tz-m.vz)*k;if(T_.hop)m.vy=5.2}
    else{const k=Math.pow(.001,dt);m.vx*=k;m.vz*=k}}
  m.vy=Math.max(m.vy-25*dt,-40);const g0=m.ground;m.ground=false;
  m.x+=m.vx*dt;if(sol(m.x,m.y,m.z)){m.x-=m.vx*dt;if(g0&&!m.air&&!sol(m.x,m.y+1.05,m.z))m.vy=7.2;else if(!g0)m.vx*=-.3;else m.ty+=Math.PI*.6}
  m.z+=m.vz*dt;if(sol(m.x,m.y,m.z)){m.z-=m.vz*dt;if(g0&&!m.air&&!sol(m.x,m.y+1.05,m.z))m.vy=7.2;else if(!g0)m.vz*=-.3;else m.ty+=Math.PI*.6}
  m.y+=m.vy*dt;if(sol(m.x,m.y,m.z)){m.y-=m.vy*dt;if(m.vy<0){m.ground=true;
      if(m.air){m.air=0;sfx.thud(.1);if(m.hp<=0||m.vy<-18){popMob(m,null,0);continue}}}m.vy=0}
  if(m.y<-20){removeMob(m);continue}
  if(m.air){m.rx+=m.sx*dt;m.rz+=m.sz*dt}else{const k=Math.min(1,dt*10);m.rx+=(Math.round(m.rx/6.283)*6.283-m.rx)*k;m.rz+=(Math.round(m.rz/6.283)*6.283-m.rz)*k}
  if(m.head){const dx=P.x-m.x,dz=P.z-m.z,d=Math.hypot(dx,dz);const want=inGame&&d<6&&!m.walk?clamp(wrapA(Math.atan2(-dx,-dz)-m.yaw),-.9,.9):0;m.head.rotation.y+=(want-m.head.rotation.y)*Math.min(1,dt*6)}
  m.g.position.set(m.x,m.y,m.z);m.g.rotation.set(m.rx,m.yaw,m.rz);tintModel(m,m.hurt);
  animModel(m,dt,m.ground?Math.hypot(m.vx,m.vz):0,!m.ground,t)}}
function naturalMobs(n){if(!S.mobs)return;let tries=0;while(n>0&&tries++<200){const a=Math.random()*6.283,r=10+Math.random()*W*.36,x=Math.floor(C+Math.cos(a)*r),z=Math.floor(C+Math.sin(a)*r);
  let y=H-1;while(y>0&&!get(x,y-1,z))y--;if(get(x,y-1,z)!==GRASS)continue;spawnMob((Math.random()*4)|0,x+.5,y,z+.5);n--}}
// villagers (Villagers Mod): they live in villages, chat, and complain when hit
function spawnVillagers(){for(const v of villages)spawnVillagersAt(v);for(const c of cities)spawnCityFolk(c)}
// citizens gather round the city's fountain plaza
function spawnCityFolk(c){const n=c.R>30?12:c.R>20?9:6,px=c.x+1.5,pz=c.z+1.5;
  for(let i=0;i<n;i++){const a=i/n*6.283,m=spawnMob(4,px+Math.cos(a)*5.5,c.g+1,pz+Math.sin(a)*5.5,(Math.random()*8)|0);if(m){m.hx=px;m.hz=pz}}}
function spawnVillagersAt(v){for(let i=0;i<(v.R>11?7:5);i++){const a=i/5*6.283+.4,r=3.5;
  const m=spawnMob(4,v.x+.5+Math.cos(a)*r,v.g+1,v.z+.5+Math.sin(a)*r,(Math.random()*8)|0);if(m){m.hx=v.x+.5;m.hz=v.z+.5}}}
const SAY={
  hello:['Hello!','Oh, hi there!','Welcome, traveller!','Nice day, isn’t it?','Hey! Long time no see.','Greetings, builder!'],
  chat:['I stared at a cloud for ten minutes today. Productive!','Did you know dirt is made of... dirt?','I think a chicken was following me earlier.',
    'Have you ever tried jumping? It’s crazy!','I found a cool rock, then I lost it.','Rumor has it the sun goes down every single night.',
    'I almost walked into a hole today, good thing I turned left.','Do you think the player knows we’re talking about them?',
    'I lost my favourite bucket again.','Have you seen the ducks? They look suspicious.','Do not blow up the well, please.',
    'My cousin lives in the Underworld. He never visits.','The mosslings keep eating my garden.','I am thinking about getting a car.'],
  hurt:['Why are you hitting me?','Hey! Watch where you’re swinging that!','I’m telling my mom!','Why me?! Go hit a tree or something!',
    'That’s assault! Probably!','Okay, rude.','My pixels! You’re messing up my pixels!','Not the face! NOT THE FACE!','Is that the best you’ve got? ...Please say yes.'],
  die:['Tell my cow... I loved her...','I didn’t even finish my apple...','Respawning in 3... 2... wait, do I respawn?','Nooo, I was just getting good at walking!',
    'Remember meeeee...','Well, this is awkward.','Curse you, player!','I regret nothing! Okay, maybe a little!'],
  boom:['Was that thunder, or are we in trouble?','My ears are ringing! Do I even have ears?','Who gave the player gunpowder?!','Did the ground just disappear?!',
    'Awesome! ...Wait, is my house okay?','BOOM! Haha, do it again!','Run away! Run away!','Oh great, now there’s a giant hole there.'],
  fly:['Aaaaaah!','Not again!','I can fly! Wait, no!','Whoaaa!','Put me down!'],
  gift:['Ooh, shiny! Is it edible?','For me?! You shouldn’t have! Seriously, what is this?','Five-star meal, right here.','I’m gonna put this in my pocket and forget about it forever.'],
  flee:['Nope, nope, nope, nope!','Legs, don’t fail me now!','Why am I so slow?!','I’m too young to despawn!'],
  night:['Is it dark, or did I close my eyes?','Spooky noises! I do NOT like spooky noises!','Where did the sun go?! Who stole it?!','Great, now my hair is wet.']};
SAY.guard=['Halt!','Move along, citizen.','I am watching you.','This place is under my protection.','Stop right there!','Not on my watch.'];
const pick=a=>a[(Math.random()*a.length)|0];
// security villagers turn up where there are 4 beds and 4 doors, guard the place, fight Rift wraiths, and chase anyone who hurts a villager
function chase(m,tx,tz){m.walk=true;m.flee=0;m.timer=1;m.rush=1;m.ty=Math.atan2(-(tx-m.x),-(tz-m.z))}
function angerGuards(m){for(const o of mobs)if(o.t===5&&Math.hypot(o.x-m.x,o.z-m.z)<32){o.angry=25;speak(o,'guard',true)}}
function guardTick(m,dt){if(m.bubble&&(m.bubbleT-=dt)<=0)dropBubble(m);if(!inGame)return;m.cd=(m.cd||0)-dt;if(m.angry>0)m.angry-=dt;
  let tg=null,best=16;for(const o of mobs)if(o.t===6){const d=Math.hypot(o.x-m.x,o.z-m.z);if(d<best){best=d;tg=o}}
  if(!tg&&m.angry>0&&Math.hypot(P.x-m.x,P.z-m.z)<28)tg=P;
  if(!tg)return;chase(m,tg.x,tg.z);const d=Math.hypot(tg.x-m.x,tg.z-m.z);
  if(d<1.8&&Math.abs(tg.y-m.y)<2.2&&m.cd<=0){m.cd=1;const dir={x:(tg.x-m.x)/(d||1),z:(tg.z-m.z)/(d||1)};tone('square',180,90,.05,.1);
    if(tg===P)hurtPlayer(4,'a security villager',dir);else hurtMob(tg,dir,3)}}
function wraithTick(m,dt){if(!inGame)return;m.cd=(m.cd||0)-dt;const dp=Math.hypot(P.x-m.x,P.z-m.z);
  if(dp>56||(m.y>=BASE&&light>.7)){spawnSmoke(m.x,m.y+.8,m.z,1,1,1,.9);removeMob(m);return}// they fade far away, and in daylight on the surface
  if(dp<18&&Math.abs(P.y-m.y)<8){chase(m,P.x,P.z);if(dp<1.5&&Math.abs(P.y-m.y)<2&&m.cd<=0){m.cd=1.2;hurtPlayer(3,'a Rift wraith',{x:(P.x-m.x)/(dp||1),z:(P.z-m.z)/(dp||1)})}}}
let wraithT=6,guardT=3,guardCool=0;
function spawnWraiths(dt){if(!inGame||room||visiting||!S.mobs||(wraithT-=dt)>0)return;wraithT=6+Math.random()*6;
  const rift=P.y<BASE;if(!rift)return;// wraiths live only in the Rift
  if(mobs.filter(m=>m.t===6).length>=4)return;
  for(let k=0;k<12;k++){const a=Math.random()*6.283,r=10+Math.random()*10,x=Math.floor(P.x+Math.cos(a)*r),z=Math.floor(P.z+Math.sin(a)*r);if(!inb(x,1,z))continue;
    let y=BASE-3;while(y>1&&!(get(x,y-1,z)&&!PASS[get(x,y-1,z)]&&!get(x,y,z)&&!get(x,y+1,z)))y--;if(y<=1)continue;
    spawnMob(6,x+.5,y,z+.5,0);break}}
function checkGuards(dt){if(!inGame||room||visiting||(guardT-=dt)>0)return;guardT=4;if(guardCool>0){guardCool-=4;return}
  if(mobs.some(m=>m.t===5&&Math.hypot(m.x-P.x,m.z-P.z)<40))return;
  const x0=Math.floor(P.x),y0=Math.floor(P.y),z0=Math.floor(P.z);let beds=0,doors=0,sx=0,sz=0,dp=null;
  for(let y=Math.max(1,y0-8);y<Math.min(H,y0+16);y++)for(let z=z0-22;z<=z0+22;z++)for(let x=x0-22;x<=x0+22;x++){const id=get(x,y,z);
    if(id===BED){beds++;sx+=x;sz+=z}else if(id===DOOR){doors++;if(!dp||Math.random()<.3)dp=[x,y,z]}}
  if(beds<4||doors<4)return;
  const g=spawnMob(5,dp[0]+.5,dp[1],dp[2]+.5,0);if(!g)return;let n=0;while(boxSolid(g.x-.3,g.y,g.z-.3,g.x+.3,g.y+1.9,g.z+.3,true)&&n++<4){g.z+=1}
  g.hx=sx/beds+.5;g.hz=sz/beds+.5;guardCool=30;speak(g,'guard',true);tip('A security villager has arrived to guard this place')}
let sayGlobal=0;const voicePitch=id=>.7+hash(String(id).split('').reduce((a,c)=>a*31+c.charCodeAt(0)|0,3),5)*.9;
function dropBubble(m){if(!m.bubble)return;m.g.remove(m.bubble);m.bubble.material.map.dispose();m.bubble.material.dispose();m.bubble=null}
function speak(m,kind,force){const t=now();if(!force&&(t<sayGlobal||t<(m.sayT||0)))return;const text=pick(SAY[kind]);m.sayT=t+6+Math.random()*8;sayGlobal=t+2.5;
  dropBubble(m);
  // speech bubble, wrapped onto two lines when the line is long
  const c=document.createElement('canvas');c.width=512;c.height=150;const g=c.getContext('2d');g.font='600 32px Rubik,sans-serif';
  let lines=[text];if(g.measureText(text).width>460){const w=text.split(' '),k=Math.ceil(w.length/2);lines=[w.slice(0,k).join(' '),w.slice(k).join(' ')]}
  const bw=Math.min(500,Math.max(...lines.map(l=>g.measureText(l).width))+36),bh=lines.length*38+22,top=128-bh;
  g.fillStyle='rgba(255,255,255,.94)';g.beginPath();g.roundRect?g.roundRect((512-bw)/2,top,bw,bh,18):g.rect((512-bw)/2,top,bw,bh);g.fill();
  g.beginPath();g.moveTo(240,127);g.lineTo(256,146);g.lineTo(272,127);g.fill();g.fillStyle='#1d1d22';g.textAlign='center';g.textBaseline='middle';
  lines.forEach((l,i)=>g.fillText(l,256,top+30+i*38,470));
  const s=new THREE.Sprite(new THREE.SpriteMaterial({map:new THREE.CanvasTexture(c),depthTest:false,transparent:true}));s.scale.set(2.4,.7,1);s.position.y=2.45;s.renderOrder=11;
  m.g.add(s);m.bubble=s;m.bubbleT=Math.max(3.2,text.length*.07);
  const d=Math.hypot(P.x-m.x,P.y-m.y,P.z-m.z);
  if(S.voices&&window.speechSynthesis&&d<24){try{if(force)speechSynthesis.cancel();const u=new SpeechSynthesisUtterance(text);
    u.pitch=voicePitch(m.id||m.key||'v');u.rate=kind==='fly'||kind==='flee'?1.4:1.05;u.volume=clamp(S.volume*(1-d/24),0,1);
    const vs=speechSynthesis.getVoices().filter(v=>/^en/i.test(v.lang));if(vs.length)u.voice=vs[(voicePitch(m.id||'v')*997|0)%vs.length];speechSynthesis.speak(u)}catch(e){}}}
function villagerTick(m,dt){if(m.bubble&&(m.bubbleT-=dt)<=0)dropBubble(m);
  if(!inGame||!modOn('villagers'))return;const d=Math.hypot(P.x-m.x,P.z-m.z);
  if(m.flee>0&&m.hp>0){if(d<16&&Math.random()<dt*.5)speak(m,'flee');return}
  if(d<4&&!m.greeted){m.greeted=true;speak(m,'hello')}else if(d>10)m.greeted=false;
  else if(d<9&&Math.random()<dt*.08)speak(m,envMode===0&&light<.55&&Math.random()<.5?'night':'chat')}
// last words: the bubble stays where the villager was for a moment
const ghosts=[];
function lastWords(m){const g=new THREE.Group();g.position.set(m.x,m.y,m.z);scene.add(g);const h={g,x:m.x,y:m.y,z:m.z,id:m.id,life:4};speak(h,'die',true);ghosts.push(h)}
function updateGhosts(dt){for(let i=ghosts.length-1;i>=0;i--){const h=ghosts[i];if((h.life-=dt)>0)continue;dropBubble(h);scene.remove(h.g);ghosts.splice(i,1)}}// multiplayer: each player sends their own animals; everyone else draws them as puppets
let mobStr='',mobStrT=0;
function mobString(t){if(t-mobStrT>.5){mobStrT=t;mobStr=mobs.slice(0,30).map(m=>[m.id,m.t,fx2(m.x),fx2(m.y),fx2(m.z),Math.round(m.yaw*100)/100,m.col].join(',')).join('|')}return mobStr}
function syncPuppets(owner,s){const keep=new Set();
  if(typeof s==='string'&&s)for(const e of s.split('|').slice(0,30)){const a=e.split(',');if(a.length!==7)continue;const t=+a[1],v=a.slice(2).map(Number);
    if(!(t>=0&&t<MOBS.length&&Number.isInteger(t))||!v.every(Number.isFinite))continue;const key=owner+':'+a[0].slice(0,8);keep.add(key);let p=puppets.get(key);
    if(!p){const b=buildMob(t,FLUFF_COLS[clamp(v[4]|0,0,7)]);b.g.position.set(v[0],v[1],v[2]);scene.add(b.g);p={...b,t,owner,x:v[0],y:v[1],z:v[2],yaw:v[3],phase:0,vy:0};puppets.set(key,p)}
    p.tx=v[0];p.ty=v[1];p.tz=v[2];p.tyaw=v[3]}
  for(const [k,p] of puppets)if(p.owner===owner&&!keep.has(k)){disposeModel(p);puppets.delete(k)}}
function clearPuppets(owner){for(const [k,p] of puppets)if(owner==null||p.owner===owner){disposeModel(p);puppets.delete(k)}}
function updatePuppets(dt,t){const k=1-Math.pow(.002,dt);for(const p of puppets.values()){const ox=p.x,oz=p.z,oy=p.y;
  if(Math.hypot(p.tx-p.x,p.ty-p.y,p.tz-p.z)>12){p.x=p.tx;p.y=p.ty;p.z=p.tz}else{p.x+=(p.tx-p.x)*k;p.y+=(p.ty-p.y)*k;p.z+=(p.tz-p.z)*k}
  if(p.t===4)villagerTick(p,dt);p.yaw+=wrapA(p.tyaw-p.yaw)*k;p.vy=(p.y-oy)/Math.max(dt,1e-3);p.g.position.set(p.x,p.y,p.z);p.g.rotation.y=p.yaw;tintModel(p,0);
  animModel(p,dt,Math.hypot(p.x-ox,p.z-oz)/Math.max(dt,1e-3),Math.abs(p.vy)>2,t)}}

/* ============================ hotbar and palette ============================ */
let slots=[LIGHTER,TNT,MEGA,NUKE,LAUNCHER,PLANKS,STONEBRICK,GLASS,CONCRETE[3]],sel=1;
const isBlock=id=>id>0&&id<B.length;
const isEgg=id=>id>=EGG0&&id<EGG0+MOBS.length;
const itemName=id=>isSword(id)?SWORDS[id-SWORD0]+' sword':isArmor(id)?ARM_MATS[(id-ARMOR0)>>2]+' '+ARM_PARTS[(id-ARMOR0)&3]:id===LIGHTER?'Lighter':id===LAUNCHER?'TNT launcher':isEgg(id)?MOBS[id-EGG0].name+' spawn egg':MOD_ITEMS[id]?MOD_ITEMS[id][0]:B[id].name;
const itemTile=id=>isSword(id)?T.swords[id-SWORD0]:isArmor(id)?T.armor[id-ARMOR0]:id===LIGHTER?T.lighter:id===LAUNCHER?T.launcher:B[id].t[1];
const iconCache={};
function icon(id){if(iconCache[id])return iconCache[id];const c=document.createElement('canvas');c.width=c.height=48;const x=c.getContext('2d');
  x.imageSmoothingEnabled=false;
  if(isEgg(id)){const e=MOBS[id-EGG0].egg;x.fillStyle=e[0];x.beginPath();x.ellipse(24,26,14,18,0,0,7);x.fill();x.fillStyle=e[1];
    for(const [a,b,r] of [[19,17,3],[30,24,4],[21,32,3.5],[29,36,2.5],[24,9,2]]){x.beginPath();x.arc(a,b,r,0,7);x.fill()}
    x.strokeStyle='rgba(0,0,0,.35)';x.lineWidth=2;x.beginPath();x.ellipse(24,26,14,18,0,0,7);x.stroke();return iconCache[id]=c.toDataURL()}
  if(MOD_ITEMS[id]){drawModIcon(id,x);return iconCache[id]=c.toDataURL()}
  const t=itemTile(id);
  if(isBlock(id)){const top=B[id].t[0];// little isometric cube
    const face=(tl,m,sh)=>{x.save();x.setTransform(...m);x.drawImage(atlas,(tl%COLS)*TS,(tl/COLS|0)*TS,TS,TS,0,0,1,1);x.fillStyle=`rgba(0,0,0,${sh})`;x.fillRect(0,0,1,1);x.restore()};
    face(top,[21,-11,21,11,3,13],0);face(t,[21,11,0,24,3,13],.18);face(t,[21,-11,0,24,24,24],.36);
    if(B[id].glass){x.globalCompositeOperation='destination-over';x.fillStyle='rgba(170,210,240,.25)';x.fillRect(4,2,40,44)}}
  else x.drawImage(atlas,(t%COLS)*TS,(t/COLS|0)*TS,TS,TS,4,4,40,40);
  return iconCache[id]=c.toDataURL()}
function drawHotbar(){const hb=$('#hotbar');hb.textContent='';
  slots.forEach((id,i)=>{const s=el('div','slot'+(i===sel?' sel':''));s.title=itemName(id);s.append(el('span',null,String(i+1)));
    const im=new Image();im.src=icon(id);im.alt=itemName(id);s.append(im);hb.append(s)});
  const m=el('div','shape',placeMode?['','Slab','Vertical slab'][placeMode]:'');m.title='G changes the block shape';hb.append(m);
  m.classList.toggle('hide',!placeMode);setHeld(slots[sel],isBlock(slots[sel])?[0,1,3][placeMode]:0)}
function select(i){sel=(i+9)%9;drawHotbar();tip(itemName(slots[sel]))}
let tipTimer;function tip(s){const t=$('#tip');t.textContent=s;t.style.opacity=1;clearTimeout(tipTimer);tipTimer=setTimeout(()=>t.style.opacity=0,1900)}
const ALL=[LIGHTER,LAUNCHER,BLASTER,ROCKETL,CAR,JETPACK,FIREWORK,TABLET,SWORD0,SWORD0+1,SWORD0+2,...ARM_PARTS.flatMap((_,p)=>[0,1,2].map(m=>ARMOR0+m*4+p)),...MOBS.map((m,i)=>EGG0+i),...B.map((b,i)=>i).filter(i=>i&&!B[i].noPick)];
function buildPalette(){const grid=$('#grid');grid.textContent='';
  for(const id of ALL){if(!itemOn(id))continue;const b=el('button');b.dataset.id=id;const im=new Image();im.src=icon(id);im.alt='';b.append(im,el('span',null,itemName(id)));grid.append(b)}
  const sh=$('#shapes');sh.textContent='';SHAPE_NAMES.forEach((n,i)=>{const b=el('button','sbtn'+(i===placeMode?' on':''),n);b.onclick=()=>{setShape(i);buildPalette()};sh.append(b)})}
$('#grid').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;slots[sel]=+b.dataset.id;drawHotbar();sfx.click();tip(itemName(slots[sel])+' → slot '+(sel+1))});
function setShape(i){placeMode=i;drawHotbar();tip(SHAPE_NAMES[i]+(i===1?': click the top or bottom half of a face':i===2?': hugs the face you click':''))}

/* ============================ mods ============================ */
// Built-in mod packs. Each one adds items to the palette and can be switched off in the Mods menu.
const MODS=[
  {id:'guns',name:'Gun Mod',items:[BLASTER,ROCKETL],desc:'Pixel blaster: hold the mouse to fire, every hit shatters a block into pixels. Rocket launcher: rockets explode where they land.'},
  {id:'cars',name:'Car Mod',items:[CAR],desc:'Right click the ground to drop a car. Right click it or press Q to get in. W and S drive, A and D steer, Space brakes. Drive fast into a wall to smash through it.'},
  {id:'jetpack',name:'Jetpack Mod',items:[JETPACK],desc:'Hold the jetpack and hold Space to fly up on a jet of flame.'},
  {id:'blackhole',name:'Black Hole TNT',items:[BHOLE],desc:'A TNT that opens a black hole. It swallows blocks, animals and pixels for four seconds, then blows up.'},
  {id:'villagers',name:'Villagers Mod',items:[EGG0+4],desc:'Adds the villager spawn egg. Villages come from Create World → Structures. Villagers wander, chat and talk out loud (text to speech). Hit one and it will ask you why. Right click a villager to talk.'},
  {id:'fireworks',name:'Fireworks Mod',items:[FIREWORK],desc:'Click to launch fireworks. Every one bursts in its own colours.'},
  {id:'blueprints',name:'Blueprint Tablet Mod',items:[TABLET],desc:'A tablet full of ready-made builds: cottages, castles, towers, a rocket, a giant TNT and more, plus random builds that are different every time. Click with the tablet to open it, flick through the builds in 3D, rotate one, then right click to put it down. Z undoes it.'},
  {id:'furniture',name:'Furniture Mod',items:[SOFA,COFFEE,FLAMP,PLANT,RUG,TV,FRIDGE,STOVE,COUNTER],desc:'Sofas and TVs that turn to face you, coffee tables, glowing floor lamps, potted plants, rugs, fridges, stoves and kitchen counters.'}];
const MOD_ITEMS={[BLASTER]:['Pixel blaster','guns'],[ROCKETL]:['Rocket launcher','guns'],[CAR]:['Car','cars'],[JETPACK]:['Jetpack','jetpack'],[FIREWORK]:['Firework','fireworks'],[TABLET]:['Blueprint tablet','blueprints']};
S.mods=S.mods&&typeof S.mods==='object'?{...S.mods}:{};
const modOn=id=>S.mods[id]===true;// every mod starts switched off
const modOf=id=>MOD_ITEMS[id]?MOD_ITEMS[id][1]:id===EGG0+4?'villagers':isBlock(id)&&B[id].mod||null;
const itemOn=id=>{const m=modOf(id);return !m||modOn(m)};
function drawModIcon(id,x){const R=(c,a,b,w,h)=>{x.fillStyle=c;x.fillRect(a,b,w,h)};
  if(id===BLASTER){R('#3a3f4c',6,17,32,11);R('#5fd3ff',9,19,26,3);R('#3a3f4c',28,13,12,6);R('#2a2d36',12,27,9,14);R('#ff4fd8',38,19,7,6)}
  else if(id===ROCKETL){R('#4b5a3a',3,18,38,12);R('#2e3826',9,29,8,12);R('#d62c28',38,15,8,18);R('#cfd6dd',30,20,4,8)}
  else if(id===CAR){R('#e2322b',3,22,42,12);R('#9fd0f0',14,13,19,10);R('#e2322b',12,11,23,3);R('#1b1b1f',7,31,11,11);R('#1b1b1f',30,31,11,11);R('#b8bcc6',10,34,5,5);R('#b8bcc6',33,34,5,5);R('#fff3a0',41,24,4,4)}
  else if(id===JETPACK){R('#7a8290',11,6,11,30);R('#7a8290',26,6,11,30);R('#3a3f4c',19,10,10,20);R('#ffb02e',12,36,9,7);R('#ffb02e',27,36,9,7);R('#ff5a1e',14,42,5,5);R('#ff5a1e',29,42,5,5)}
  else if(id===TABLET){R('#1c1f26',8,4,32,40);R('#5fb8ff',11,8,26,30);R('#f4c84a',16,22,8,10);R('#c0503a',15,18,10,4);R('#7fd46a',26,26,8,6);R('#3a3f4c',22,40,4,2)}
  else if(id===FIREWORK){R('#d62c28',19,13,11,22);R('#ffd23f',19,19,11,4);x.fillStyle='#2f6fe0';x.beginPath();x.moveTo(17,13);x.lineTo(24.5,2);x.lineTo(32,13);x.fill();R('#8a6a3c',23,35,3,12)}}
function modModel(id){const g=new THREE.Group();
  const bx=(w,h,d,c,x,y,z)=>{const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),new THREE.MeshBasicMaterial({color:c,vertexColors:true}));m.position.set(x,y,z);g.add(m);return m};
  if(id===BLASTER){bx(.08,.1,.42,'#3a3f4c',0,0,-.1);bx(.085,.03,.3,'#5fd3ff',0,.045,-.12);bx(.06,.14,.07,'#2a2d36',0,-.11,.06);bx(.05,.05,.05,'#ff4fd8',0,0,-.33)}
  else if(id===ROCKETL){bx(.13,.13,.62,'#4b5a3a',0,.02,-.1);bx(.135,.135,.08,'#d62c28',0,.02,-.39);bx(.06,.14,.07,'#2e3826',0,-.11,.08)}
  else if(id===CAR){const c=carModel(0);c.g.scale.setScalar(.12);c.g.rotation.y=.6;g.add(c.g)}
  else if(id===JETPACK){bx(.1,.24,.1,'#7a8290',-.06,0,0);bx(.1,.24,.1,'#7a8290',.06,0,0);bx(.07,.16,.06,'#3a3f4c',0,0,.05);bx(.08,.05,.08,'#ffb02e',-.06,-.14,0);bx(.08,.05,.08,'#ffb02e',.06,-.14,0)}
  else if(id===TABLET){bx(.26,.34,.02,'#1c1f26',0,.02,0);bx(.22,.28,.005,'#5fb8ff',0,.025,-.011).material.color.set('#7cc6ff');g.rotation.x=-.5}
  else if(id===FIREWORK){bx(.06,.2,.06,'#d62c28',0,0,0);bx(.065,.04,.065,'#ffd23f',0,.04,0);bx(.015,.18,.015,'#8a6a3c',0,-.19,0);
    const cone=new THREE.Mesh(new THREE.ConeGeometry(.045,.08,8),new THREE.MeshBasicMaterial({color:'#2f6fe0'}));cone.position.y=.14;g.add(cone)}
  return g}
const rightVec=()=>new THREE.Vector3(Math.cos(P.yaw),0,-Math.sin(P.yaw));
function muzzlePos(){return EYE.clone().addScaledVector(LOOK,.6).addScaledVector(rightVec(),view===0?.22:.35).add(new THREE.Vector3(0,-.18,0))}

/* ---------- Gun Mod ---------- */
const tracers=[];for(let i=0;i<16;i++){const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute([0,0,0,0,0,0],3));
  const l=new THREE.Line(g,new THREE.LineBasicMaterial({color:0x8ff4ff,transparent:true,opacity:0,fog:false}));l.frustumCulled=false;l.visible=false;scene.add(l);tracers.push({l,t:0})}
let trNext=0,shootAct=null,shootT=0,muzzleT=0;
const muzzle=new THREE.Mesh(new THREE.SphereGeometry(.05,8,6),new THREE.MeshBasicMaterial({color:0xff9cf0,transparent:true,blending:THREE.AdditiveBlending,depthWrite:false}));
muzzle.position.set(0,0,-.37);muzzle.visible=false;hand.add(muzzle);
function tracer(a,b){const t=tracers[trNext];trNext=(trNext+1)%tracers.length;const p=t.l.geometry.attributes.position;
  p.setXYZ(0,a.x,a.y,a.z);p.setXYZ(1,b.x,b.y,b.z);p.needsUpdate=true;t.t=.09;t.l.visible=true}
function updateGuns(dt){for(const t of tracers){if(t.t<=0)continue;t.t-=dt;t.l.material.opacity=Math.max(0,t.t/.09);if(t.t<=0)t.l.visible=false}
  muzzleT-=dt;muzzle.visible=muzzleT>0&&heldKey.startsWith(BLASTER+'_')&&view===0;if(muzzle.visible)muzzle.scale.setScalar(1+Math.random())}
function fireBlaster(){const t=now();
  const d=new THREE.Vector3(LOOK.x+(Math.random()-.5)*.014,LOOK.y+(Math.random()-.5)*.014,LOOK.z+(Math.random()-.5)*.014).normalize();
  const h=raycast(80,EYE,d),mh=rayMob(80,EYE,d),ch=rayCar(80,EYE,d);let end=null;
  if(mh&&(!h||mh.t<h.t)&&(!ch||mh.t<ch.t)){hurtMob(mh.m,d);end=EYE.clone().addScaledVector(d,mh.t)}
  else if(ch&&(!h||ch.t<h.t)){end=EYE.clone().addScaledVector(d,ch.t);ch.c.ix+=d.x*2;ch.c.iz+=d.z*2;ch.c.hits=(ch.c.hits||0)+1;
    for(let k=0;k<6;k++)spawnChip(end.x,end.y,end.z,(Math.random()-.5)*6,Math.random()*5,(Math.random()-.5)*6,1,.8,.3,.3,.06,14);if(ch.c.hits>=25)wreckCar(ch.c,[end.x,end.y,end.z],3)}
  else if(h){end=new THREE.Vector3(h.hx,h.hy,h.hz);
    if(!B[h.id].hard&&canEdit()){if(!shootAct||t-shootT>1.5||!undo.includes(shootAct)){begin();shootAct=cur;cur=null}shootT=t;
      const id=h.id,sh=shp(h.x,h.y,h.z);setBlock(h.x,h.y,h.z,0,shootAct);
      if(B[id].tnt)spawnLit(h.x+.5,h.y+.5,h.z+.5,id,.12,d.x*4,2,d.z*4,shootAct,8);
      else if(S.pixels)shatter(h.x,h.y,h.z,id,sh,[h.hx-d.x*2,h.hy-d.y*2,h.hz-d.z*2],2.2,Math.floor(pixBudget()*.04));else chipsOf(h.x+.5,h.y+.5,h.z+.5,id,8,5,2)}
    else for(let k=0;k<6;k++)spawnChip(end.x,end.y,end.z,(Math.random()-.5)*5,Math.random()*4,(Math.random()-.5)*5,1,.9,.5,.25,.05,14)}
  else end=EYE.clone().addScaledVector(d,80);
  tracer(muzzlePos(),end);muzzleT=.05;P.pitch=Math.min(1.55,P.pitch+.006);swayY-=6;
  noise('bandpass',2400,600,.09,.09);tone('square',880,220,.03,.07)}
const rockets=[];
function spawnRocket(x,y,z,vx,vy,vz,remote){const g=new THREE.Group();
  const body=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.16,.16,.6)),new THREE.MeshBasicMaterial({color:'#cfd6dd',vertexColors:true}));
  const tipM=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.17,.17,.14)),new THREE.MeshBasicMaterial({color:'#d62c28',vertexColors:true}));tipM.position.z=-.32;g.add(body,tipM);
  g.position.set(x,y,z);g.lookAt(x-vx,y-vy,z-vz);scene.add(g);rockets.push({g,x,y,z,vx,vy,vz,life:4,remote});
  if(room&&!remote)outFx.push(['R',fx2(x),fx2(y),fx2(z),fx2(vx),fx2(vy),fx2(vz)].join(','))}
function fireRocket(){if(!canEdit())return;const o=muzzlePos();spawnRocket(o.x,o.y,o.z,LOOK.x*32,LOOK.y*32,LOOK.z*32,false);
  P.vx-=LOOK.x*4;P.vz-=LOOK.z*4;swayY-=20;sfx.launch();for(let k=0;k<6;k++)spawnSmoke(o.x,o.y,o.z,.5,.8,.4,.9)}
function updateRockets(dt){for(let k=rockets.length-1;k>=0;k--){const r=rockets[k];r.life-=dt;r.vy-=2.5*dt;
  r.x+=r.vx*dt;r.y+=r.vy*dt;r.z+=r.vz*dt;r.g.position.set(r.x,r.y,r.z);r.g.lookAt(r.x-r.vx,r.y-r.vy,r.z-r.vz);
  if(Math.random()<dt*40)spawnSmoke(r.x,r.y,r.z,.45,1,.3,.85);spawnChip(r.x,r.y,r.z,(Math.random()-.5)*2,(Math.random()-.5)*2,(Math.random()-.5)*2,1,.6,.1,.2,.07,0);
  let hit=boxHit(r.x,r.y,r.z,.12)||r.life<=0||r.y<-10;
  if(!hit)for(const m of mobs)if(Math.hypot(m.x-r.x,m.y+.4-r.y,m.z-r.z)<.8){hit=true;break}
  if(!hit)for(const c of cars)if(Math.hypot(c.x-r.x,c.y+.7-r.y,c.z-r.z)<1.4){hit=true;break}
  if(hit){scene.remove(r.g);r.g.traverse(o=>{if(o.isMesh){o.geometry.dispose();o.material.dispose()}});rockets.splice(k,1);if(!r.remote&&r.y>-10)explode(r.x,r.y,r.z,ROCKET)}}}

/* ---------- Car Mod ---------- */
const CAR_COLS=['#e2322b','#2f6fe0','#3fae4f','#ffd23f','#f2f2f2','#222630','#ff7a1a','#8a4fd8'];
const cars=[],carPuppets=new Map();let driving=null,camOff=0;
function carModel(col){const g=new THREE.Group(),parts=[],wheels=[],c=CAR_COLS[col]||CAR_COLS[0];
  const bx=(w,h,d,cl,x,y,z,p=g)=>{const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),new THREE.MeshBasicMaterial({color:cl,vertexColors:true}));
    m.position.set(x,y,z);p.add(m);parts.push({m,w,h,d,col:new THREE.Color(cl)});return m};
  bx(1.5,.5,2.7,c,0,.64,0);bx(1.52,.12,2.72,'#1d1d22',0,.4,0);bx(1.34,.5,1.3,c,0,1.14,.25);
  bx(1.36,.36,.06,'#9fd0f0',0,1.14,-.41);bx(1.36,.34,.06,'#9fd0f0',0,1.14,.91);bx(.06,.32,1.1,'#9fd0f0',-.68,1.14,.25);bx(.06,.32,1.1,'#9fd0f0',.68,1.14,.25);
  bx(.32,.16,.05,'#fff3a0',-.5,.72,-1.36);bx(.32,.16,.05,'#fff3a0',.5,.72,-1.36);bx(.3,.14,.05,'#ff3030',-.52,.74,1.36);bx(.3,.14,.05,'#ff3030',.52,.74,1.36);
  bx(.7,.04,.8,'#ffffff',0,.9,-.9);
  for(const [x,z] of [[-.74,-.88],[.74,-.88],[-.74,.88],[.74,.88]]){const p=new THREE.Group();p.rotation.order='YXZ';p.position.set(x,.32,z);g.add(p);
    bx(.26,.6,.6,'#1b1b1f',0,0,0,p);bx(.27,.24,.24,'#b8bcc6',0,0,0,p);wheels.push(p)}
  return {g,parts,wheels}}
function spawnCar(x,y,z,yaw,col){if(cars.length>=8){tip('8 cars at most');return null}const c0=col==null?(Math.random()*8)|0:clamp(col|0,0,7),b=carModel(c0);scene.add(b.g);
  const car={...b,col:c0,x,y,z,yaw,speed:0,vy:0,ix:0,iz:0,air:0,rx:0,rz:0,sx:0,sz:0,steer:0,spin:0,lift:0,ground:false,hits:0,id:Math.random().toString(36).slice(2,7)};
  cars.push(car);placeCarMesh(car);return car}
function removeCar(c){if(driving===c)exitCar();disposeModel(c);const i=cars.indexOf(c);if(i>=0)cars.splice(i,1)}
function carBox(c,x,y,z,lo){const fx=-Math.sin(c.yaw)*.72,fz=-Math.cos(c.yaw)*.72,h=.7;
  for(const s of [1,-1]){const cx=x+fx*s,cz=z+fz*s;if(boxSolid(cx-h,y+lo,cz-h,cx+h,y+1.45,cz+h,true))return true}return false}
function rayCar(max,o=EYE,d=LOOK){let best=null;for(const c of cars){const cx=c.x-o.x,cy=c.y+.8-o.y,cz=c.z-o.z,t=cx*d.x+cy*d.y+cz*d.z;
  if(t<0||t>max)continue;const px=cx-d.x*t,py=cy-d.y*t,pz=cz-d.z*t;if(px*px+py*py*2.5+pz*pz<1.5&&(!best||t<best.t))best={c,t}}return best}
function nearestCar(r){let best=null,bd=r;for(const c of cars){const d=Math.hypot(c.x-P.x,c.z-P.z);if(d<bd&&Math.abs(c.y-P.y)<2.5){bd=d;best=c}}return best}
function enterCar(c){driving=c;camOff=0;carCamYaw=c.yaw;P.fly=false;tip('W and S drive · A and D steer · Space brakes · Q gets out');sfx.click();tone('sawtooth',70,140,.05,.4)}
function exitCar(){const c=driving;if(!c)return;driving=null;const rx=Math.cos(c.yaw),rz=-Math.sin(c.yaw);let x=c.x-rx*1.7,z=c.z-rz*1.7,y=c.y,n=0;
  while(collides(x,y,z)&&n++<10)y+=1;Object.assign(P,{x,y,z,vx:0,vy:0,vz:0,yaw:c.yaw})}
function smashFront(c){const fx=-Math.sin(c.yaw),fz=-Math.cos(c.yaw),cx=c.x+fx*1.7,cz=c.z+fz*1.7,o=[c.x,c.y+.7,c.z],pw=Math.abs(c.speed)/4;let n=0;
  if(!canEdit())return;begin();const act=cur;cur=null;
  for(let by=Math.floor(c.y+.3);by<=Math.floor(c.y+1.6);by++)for(let bz=Math.floor(cz-1.1);bz<=Math.floor(cz+1.1);bz++)for(let bx=Math.floor(cx-1.1);bx<=Math.floor(cx+1.1);bx++){
    const id=get(bx,by,bz);if(!id||B[id].hard)continue;const sh=shp(bx,by,bz);setBlock(bx,by,bz,0,act);n++;
    if(B[id].tnt){spawnLit(bx+.5,by+.5,bz+.5,id,.4,fx*8,4,fz*8,act,10);continue}
    if(S.pixels)shatter(bx,by,bz,id,sh,o,pw,200);else chipsOf(bx+.5,by+.5,bz+.5,id,6,6,3)}
  if(!act.size){const i=undo.lastIndexOf(act);if(i>=0)undo.splice(i,1)}
  if(n){noise('lowpass',900,80,.25,.5);shake=Math.min(1.2,shake+.5);c.speed*=.75}}
function wreckCar(c,o,power){burstParts(c,o,power||3);fireball(c.x,c.y+.8,c.z,2.2);for(let i=0;i<10;i++)spawnSmoke(c.x+(Math.random()-.5)*2,c.y+1,c.z+(Math.random()-.5)*2,1.6,2.5,1,.3);
  boomSound(3,Math.hypot(P.x-c.x,P.z-c.z));if(room)outFx.push(['C',fx2(c.x),fx2(c.y),fx2(c.z),c.col].join(','));removeCar(c)}
function blastCars(x,y,z,r){for(const c of cars.slice()){const dx=c.x-x,dy=c.y+.6-y,dz=c.z-z,d=Math.hypot(dx,dy,dz)||.1;if(d>r*2.5)continue;
  if(d<r*.55){wreckCar(c,[x,y,z],r);continue}const f=(1-d/(r*2.5))*r*3.2;c.ix+=dx/d*f;c.iz+=dz/d*f;c.vy+=f*.8+dy/d*f;c.air=1;c.ground=false;
  c.sx=(Math.random()-.5)*f*1.2;c.sz=(Math.random()-.5)*f*1.2}}
function placeCarMesh(c){c.g.position.set(c.x,c.y+c.lift,c.z);c.g.rotation.set(0,0,0);c.g.rotation.order='YXZ';c.g.rotation.set(c.rx,c.yaw,c.rz);
  c.wheels.forEach((w,i)=>{w.rotation.set(c.spin,i<2?c.steer*.5:0,0)})}
function updateCars(dt){for(const c of cars.slice()){const drv=driving===c&&mode==='play';let thr=0,st=0,brake=false;
  if(drv){thr=(keys.KeyW?1:0)-(keys.KeyS?1:0);st=(keys.KeyA?1:0)-(keys.KeyD?1:0);brake=!!keys.Space}
  if(c.ground&&!c.air){if(thr>0)c.speed+=(c.speed<0?30:15)*dt;else if(thr<0)c.speed-=(c.speed>0?30:11)*dt;else c.speed*=Math.pow(.45,dt);
    if(brake)c.speed*=Math.pow(.02,dt);c.speed=clamp(c.speed,-10,30)}else c.speed*=Math.pow(.85,dt);
  c.steer+=(st-c.steer)*Math.min(1,dt*7);if(c.ground)c.yaw+=c.steer*dt*1.9*clamp(c.speed/7,-1,1);
  const fx=-Math.sin(c.yaw),fz=-Math.cos(c.yaw),dk=Math.pow(c.ground?.04:.75,dt);c.ix*=dk;c.iz*=dk;
  const vx=fx*c.speed+c.ix,vz=fz*c.speed+c.iz;c.vy=Math.max(c.vy-25*dt,-40);const g0=c.ground;c.ground=false;
  for(const ax of ['x','z']){const v=ax==='x'?vx:vz;if(!v)continue;const old=c[ax];c[ax]+=v*dt;
    if(carBox(c,c.x,c.y,c.z,.55)){if(g0&&!c.air&&!carBox(c,c.x,c.y+1.02,c.z,.02)){c.y+=1.02;c.lift-=1.02}
      else{const sp=Math.abs(c.speed);if(sp>12)smashFront(c);if(carBox(c,c.x,c.y,c.z,.55)){c[ax]=old;if(sp>6){sfx.thud(.15);if(drv)shake=Math.min(1,shake+.3)}c.speed*=-.25;c.ix*=-.3;c.iz*=-.3}}}
    else{let n=0;while(carBox(c,c.x,c.y,c.z,.02)&&n++<6){c.y+=.1;c.lift-=.1}}}
  c.y+=c.vy*dt;if(carBox(c,c.x,c.y,c.z,.02)){c.y-=c.vy*dt;if(c.vy<0){c.ground=true;if(c.air){c.air=0;if(c.vy<-22){wreckCar(c,null,2);continue}sfx.thud(.2)}}c.vy=0}
  if(c.y<-20){removeCar(c);continue}
  if(c.air){c.rx+=c.sx*dt;c.rz+=c.sz*dt}else{const k=Math.min(1,dt*8);c.rx+=(Math.round(c.rx/6.283)*6.283-c.rx)*k;c.rz+=(Math.round(c.rz/6.283)*6.283-c.rz)*k}
  if(Math.abs(c.speed)>3)for(const m of mobs){const dx=m.x-c.x,dz=m.z-c.z;if(Math.hypot(dx,dz)<1.7&&Math.abs(m.y-c.y)<1.5&&!m.air){
    m.vx=fx*c.speed*1.1+dx*2;m.vz=fz*c.speed*1.1+dz*2;m.vy=6+Math.abs(c.speed)*.3;m.air=1;m.ground=false;m.sx=(Math.random()-.5)*12;m.sz=(Math.random()-.5)*12;m.hp--;m.hurt=.35;m.flee=4;tone('triangle',400,120,.06,.12)}}
  if(drv&&Math.abs(c.speed)>.5&&Math.random()<dt*Math.abs(c.speed)*.4)spawnSmoke(c.x-fx*1.4,c.y+.4,c.z-fz*1.4,.4,.8,.3,.85);
  c.lift*=Math.pow(.0005,dt);c.spin+=c.speed*dt/.3;placeCarMesh(c);tintModel(c,0)}
  if(driving){Object.assign(P,{x:driving.x,y:driving.y+.3,z:driving.z,vx:0,vy:0,vz:0,fly:false,yaw:driving.yaw,pitch:0});if(held<0)camOff*=Math.pow(.4,dt)}}
let carStr='',carStrT=0;
function carString(t){if(t-carStrT>.2){carStrT=t;carStr=cars.map(c=>[c.id,fx2(c.x),fx2(c.y),fx2(c.z),Math.round(c.yaw*100)/100,c.col,Math.round(c.rx*100)/100,Math.round(c.rz*100)/100,Math.round(c.speed)].join(',')).join('|')}return carStr}
function syncCars(owner,s){const keep=new Set();
  if(typeof s==='string'&&s)for(const e of s.split('|').slice(0,8)){const a=e.split(','),v=a.slice(1).map(Number);if(a.length!==9||!v.every(Number.isFinite))continue;
    const key=owner+':'+a[0].slice(0,8);keep.add(key);let p=carPuppets.get(key);
    if(!p){const b=carModel(clamp(v[4]|0,0,7));scene.add(b.g);p={...b,owner,x:v[0],y:v[1],z:v[2],yaw:v[3],rx:0,rz:0,spin:0,steer:0,lift:0};carPuppets.set(key,p)}
    Object.assign(p,{tx:v[0],ty:v[1],tz:v[2],tyaw:v[3],trx:v[5],trz:v[6],sp:v[7]})}
  for(const [k,p] of carPuppets)if(p.owner===owner&&!keep.has(k)){disposeModel(p);carPuppets.delete(k)}}
function clearCarPuppets(owner){for(const [k,p] of carPuppets)if(owner==null||p.owner===owner){disposeModel(p);carPuppets.delete(k)}}
function updateCarPuppets(dt){const k=1-Math.pow(.002,dt);for(const p of carPuppets.values()){
  if(Math.hypot(p.tx-p.x,p.tz-p.z)>14){p.x=p.tx;p.y=p.ty;p.z=p.tz}else{p.x+=(p.tx-p.x)*k;p.y+=(p.ty-p.y)*k;p.z+=(p.tz-p.z)*k}
  p.yaw+=wrapA(p.tyaw-p.yaw)*k;p.rx+=(p.trx-p.rx)*k;p.rz+=(p.trz-p.rz)*k;p.spin+=p.sp*dt/.3;placeCarMesh(p);tintModel(p,0)}}

/* ---------- Jetpack Mod ---------- */
let jetSnd=0;
function jetpack(dt){P.vy=Math.min(P.vy+48*dt,9);const bx=P.x+Math.sin(P.yaw)*.3,bz=P.z+Math.cos(P.yaw)*.3;
  for(let i=0;i<3;i++)spawnChip(bx+(Math.random()-.5)*.3,P.y+.7,bz+(Math.random()-.5)*.3,(Math.random()-.5)*1.5,-6-Math.random()*4,(Math.random()-.5)*1.5,1,.45+Math.random()*.4,.08,.25+Math.random()*.2,.08,0);
  if(Math.random()<dt*8)spawnSmoke(bx,P.y+.3,bz,.5,1,-.5,.8);if((jetSnd-=dt)<=0){jetSnd=.12;noise('lowpass',1600,500,.05,.14)}}

/* ---------- Fireworks Mod ---------- */
const fireworks=[];
function seeded(s){return()=>{s=(s*16807)%2147483647;return s/2147483647}}
function launchFirework(x,y,z,seed,remote){const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(.12,.36,.12)),new THREE.MeshBasicMaterial({color:'#d62c28',vertexColors:true}));
  m.position.set(x,y,z);scene.add(m);const r=seeded(seed);fireworks.push({m,x,y,z,vy:15+r()*5,t:0,fuse:1+r()*.5,seed});
  if(room&&!remote)outFx.push(['F',fx2(x),fx2(y),fx2(z),seed].join(','));tone('sawtooth',260,900,.04,.6)}
function useFirework(h){const s=1+((Math.random()*2147483000)|0);
  if(h)launchFirework(h.hx+h.nx*.3,h.hy+h.ny*.3+.2,h.hz+h.nz*.3,s,false);else{const o=EYE.clone().addScaledVector(LOOK,2);launchFirework(o.x,o.y,o.z,s,false)}}
const FW_COLS=[[1,.25,.25],[1,.8,.2],[.3,1,.4],[.3,.6,1],[.9,.4,1],[1,1,1],[1,.55,.15],[.3,1,1]];
function burstFirework(f){const r=seeded(f.seed+7),c1=FW_COLS[(r()*8)|0],c2=FW_COLS[(r()*8)|0],shape=(r()*3)|0,n=150;
  for(let i=0;i<n;i++){let dx,dy,dz;if(shape===1){const a=i/n*6.283;dx=Math.cos(a);dy=(r()-.5)*.15;dz=Math.sin(a)}
    else{const u=r()*2-1,a=r()*6.283,q=Math.sqrt(1-u*u);dx=Math.cos(a)*q;dy=u;dz=Math.sin(a)*q}
    const sp=shape===2?4+r()*9:9+r()*2,c=i%2?c1:c2;spawnChip(f.x,f.y,f.z,dx*sp,dy*sp,dz*sp,c[0],c[1],c[2],1.3+r()*.8,.12,3)}
  const d=Math.hypot(P.x-f.x,P.y-f.y,P.z-f.z);flashV=Math.min(.35,flashV+6/(10+d));noise('highpass',1200,4000,Math.max(.03,.2-d/300),.6);tone('sine',140,50,Math.max(.03,.25-d/300),.4)}
function updateFireworks(dt){for(let k=fireworks.length-1;k>=0;k--){const f=fireworks[k];f.t+=dt;f.y+=f.vy*dt;f.vy-=5*dt;f.m.position.set(f.x,f.y,f.z);
  spawnChip(f.x,f.y-.2,f.z,(Math.random()-.5),-2,(Math.random()-.5),1,.85,.4,.4,.05,2);
  if(f.t>=f.fuse||boxHit(f.x,f.y+.2,f.z,.05)){burstFirework(f);scene.remove(f.m);f.m.geometry.dispose();f.m.material.dispose();fireworks.splice(k,1)}}}

/* ---------- Black Hole TNT ---------- */
const holes=[];
function spawnHole(x,y,z,remote){const core=new THREE.Mesh(new THREE.SphereGeometry(1,24,16),new THREE.MeshBasicMaterial({color:0x000000,fog:false}));
  const disk=new THREE.Mesh(new THREE.RingGeometry(1.15,2.6,48),new THREE.MeshBasicMaterial({color:0xb070ff,transparent:true,opacity:.75,side:THREE.DoubleSide,blending:THREE.AdditiveBlending,depthWrite:false,fog:false}));
  disk.rotation.x=-Math.PI/2+.35;const g=new THREE.Group();g.add(core,disk);g.position.set(x,y,z);scene.add(g);
  let act=null;if(!remote){chainAct();act=cur;cur=null}
  holes.push({g,core,disk,x,y,z,t:0,life:4,remote,act,eatT:0});
  if(room&&!remote)outFx.push(['H',fx2(x),fx2(y),fx2(z)].join(','));noise('lowpass',300,40,.35,4);tone('sine',70,28,.3,4)}
function updateHoles(dt){for(const h of holes.slice()){h.t+=dt;const k=Math.min(1,h.t/h.life),R=1+k*5,s=.3+k*1.2+Math.sin(h.t*30)*.05;
  h.core.scale.setScalar(s);h.disk.scale.setScalar(.6+k*1.6);h.disk.rotation.z+=dt*5;h.disk.material.color.setHSL(.75-k*.15,1,.6);
  if(!h.remote&&(h.eatT-=dt)<=0){h.eatT=.07;let n=0;
    for(let i=0;i<70&&n<16;i++){const dx=(Math.random()*2-1)*R,dy=(Math.random()*2-1)*R,dz=(Math.random()*2-1)*R;if(dx*dx+dy*dy+dz*dz>R*R)continue;
      const bx=Math.floor(h.x+dx),by=Math.floor(h.y+dy),bz=Math.floor(h.z+dz);if(!inb(bx,by,bz))continue;const id=get(bx,by,bz);if(!id||B[id].hard)continue;
      const sh=shp(bx,by,bz);setBlock(bx,by,bz,0,h.act);n++;
      if(B[id].tnt){spawnLit(bx+.5,by+.5,bz+.5,id,.8+Math.random(),0,0,0,h.act,8);continue}
      if(Math.random()<.35&&spawnFlyer(bx+.5,by+.5,bz+.5,id,sh,0,0,0,null))continue;if(S.pixels)shatter(bx,by,bz,id,sh,[h.x,h.y,h.z],-2.5,60)}}
  const pull=(px,py,pz,str)=>{const dx=h.x-px,dy=h.y-py,dz=h.z-pz,d=Math.hypot(dx,dy,dz)||.01,f=str/(1+d*.2);return [dx/d*f,dy/d*f,dz/d*f,d]};
  for(let i=flyers.length-1;i>=0;i--){const f=flyers[i],[ax,ay,az,d]=pull(f.x,f.y,f.z,70);f.vx+=ax*dt;f.vy+=ay*dt+25*dt;f.vz+=az*dt;if(d<s+.5)removeFlyer(i)}
  for(const e of lit){const [ax,ay,az]=pull(e.x,e.y,e.z,50);e.vx+=ax*dt;e.vy+=ay*dt+20*dt;e.vz+=az*dt}
  for(let i=0;i<phigh;i++){if(pl[i]<=0)continue;const j=i*3,[ax,ay,az,d]=pull(pp[j],pp[j+1],pp[j+2],90);pv[j]+=ax*dt;pv[j+1]+=ay*dt+26*dt;pv[j+2]+=az*dt;prest[i]=0;if(d<s)pl[i]=0}
  for(const m of mobs.slice()){const [ax,ay,az,d]=pull(m.x,m.y+.4,m.z,45);if(d>R*3)continue;m.vx+=ax*dt;m.vy+=ay*dt+25*dt;m.vz+=az*dt;m.air=1;m.ground=false;m.sx=5;m.sz=3;if(d<s+.6)popMob(m,[h.x,h.y,h.z],-3)}
  for(const c of cars.slice()){const [ax,ay,az,d]=pull(c.x,c.y+.6,c.z,35);if(d>R*3)continue;c.ix+=ax*dt;c.iz+=az*dt;c.vy+=ay*dt+20*dt;c.air=1;c.ground=false;if(d<s+1)wreckCar(c,[h.x,h.y,h.z],-2)}
  if(inGame&&!driving){const [ax,ay,az,d]=pull(P.x,P.y+.9,P.z,28);if(d<R*3){P.vx+=ax*dt;P.vy+=ay*dt;P.vz+=az*dt}}
  if(h.t>=h.life){scene.remove(h.g);h.core.geometry.dispose();h.core.material.dispose();h.disk.geometry.dispose();h.disk.material.dispose();holes.splice(holes.indexOf(h),1);
    if(!h.remote){if(h.act&&undo.includes(h.act)){lastBoomAct=h.act;lastBoomT=now()}explode(h.x,h.y,h.z,BHOLE,true)}}}}

function clearMods(){driving=null;while(cars.length)removeCar(cars[cars.length-1]);
  for(const r of rockets)scene.remove(r.g);rockets.length=0;for(const f of fireworks)scene.remove(f.m);fireworks.length=0;
  for(const h of holes)scene.remove(h.g);holes.length=0;for(const t of tracers){t.t=0;t.l.visible=false}}
function updateMods(dt){updateGuns(dt);updateRockets(dt);updateCars(dt);updateFireworks(dt);updateHoles(dt)}

/* ---------- Mods menu ---------- */
function renderMods(){const box=$('#modList');box.textContent='';
  for(const m of MODS){const on=modOn(m.id),card=el('div','mod'+(on?' on':'')),ic=el('div','micons');
    for(const id of m.items){const im=new Image();im.src=icon(id);im.alt='';ic.append(im)}
    const meta=el('div','mmeta');meta.append(el('h3',null,m.name),el('p',null,m.desc));
    const acts=el('div','acts'),tg=el('button','sbtn'+(on?' on':' ghost'),on?'On':'Off');tg.setAttribute('aria-pressed',on);
    tg.onclick=()=>{S.mods[m.id]=!on;saveS();if(on)slots=slots.map(id=>m.items.includes(id)?PLANKS:id);drawHotbar();renderMods();tip(m.name+(on?' off':' on'))};
    const add=el('button','sbtn ghost','Add to hotbar');add.disabled=!on;
    add.onclick=()=>{m.items.forEach((id,i)=>{if(!slots.includes(id))slots[Math.max(0,8-i)]=id});drawHotbar();tip(m.name+' items are in your hotbar')};
    acts.append(tg,add);card.append(ic,meta,acts);box.append(card)}
  if(userMods.length){box.append(el('h3',null,'Your uploaded mods'));
    for(const m of userMods){const card=el('div','mod'+(m.on?' on':'')),meta=el('div','mmeta');
      meta.append(el('h3',null,str(m.name,32)||'Mod file'),el('p',null,m._err?'This mod hit an error: '+m._err:'Custom JS mod. It runs in your browser and stays in this list until you remove it.'));
      const acts=el('div','acts'),tg=el('button','sbtn'+(m.on?' on':' ghost'),m.on?'On':'Off');tg.setAttribute('aria-pressed',!!m.on);
      tg.onclick=()=>{m.on=!m.on;saveUserMods();m.on?activateMod(m):deactivateMod(m);renderMods()};
      const rm=el('button','sbtn danger','Remove');rm.onclick=()=>{deactivateMod(m);userMods=userMods.filter(x=>x!==m);saveUserMods();renderMods()};
      acts.append(tg,rm);card.append(meta,acts);box.append(card)}}}

/* ---------- uploaded JS mods ---------- */
// A mod file is a plain .js script that gets a Build object: onTick, onKey, player,
// getBlock/setBlock, tip, THREE, scene… It runs in this browser and saves in the mod list.
let userMods=[];try{userMods=JSON.parse(localStorage.getItem('build:userMods')||'[]');if(!Array.isArray(userMods))userMods=[]}catch(e){userMods=[]}
const saveUserMods=()=>{try{localStorage.setItem('build:userMods',JSON.stringify(userMods))}catch(e){tip('Not enough space to save that mod')}};
const activeMods=[];
function makeModAPI(m){const h={tick:[],key:[],disable:[]};
  const api={version:1,THREE,scene,camera,S,player:P,
    get name(){return m.name},set name(v){m.name=str(v,32)||m.name},
    tip,clamp,now,hash,vnoise,
    getBlock:(x,y,z)=>inb(x,y,z)?get(x,y,z):0,
    setBlock:(x,y,z,id,sh)=>{if(!inb(x,y,z))return;begin();setBlock(x,y,z,Math.max(0,+id|0),cur,clamp(+sh|0,0,6));end()},
    onTick:f=>{if(typeof f==='function')h.tick.push(f)},
    onKey:f=>{if(typeof f==='function')h.key.push(f)},
    onDisable:f=>{if(typeof f==='function')h.disable.push(f)},
    particles:(x,y,z,n)=>{for(let k=0;k<((+n|0)||8);k++)spawnChip(x,y,z,(Math.random()-.5)*4,Math.random()*4,(Math.random()-.5)*4,.85,.85,.85,.5,.07,2)}};
  return {api,h}}
function activateMod(m){deactivateMod(m);const {api,h}=makeModAPI(m);m._h=h;
  try{new Function('Build','"use strict";'+m.code)(api);activeMods.push(m);m._err=''}catch(e){m._err=String(e.message||e);console.warn('[build] mod error:',e)}}
function deactivateMod(m){const i=activeMods.indexOf(m);if(i<0)return;activeMods.splice(i,1);
  if(m._h)for(const f of m._h.disable){try{f()}catch(e){}}m._h=null}
function runModTicks(dt){for(const m of activeMods)for(const f of m._h.tick){try{f(dt)}catch(e){console.warn('[build] mod tick error:',e)}}}
addEventListener('keydown',e=>{if(e.target&&e.target.matches&&e.target.matches('input,select,textarea'))return;
  for(const m of activeMods)for(const f of m._h.key){try{if(f(e.code,true)===true)e.preventDefault()}catch(_){}}},true);
addEventListener('keyup',e=>{for(const m of activeMods)for(const f of m._h.key){try{f(e.code,false)}catch(_){}}},true);
for(const m of userMods)if(m.on)activateMod(m);
$('#modUpload').onclick=()=>$('#modFile').click();
$('#modFile').onchange=e=>{const f=e.target.files[0];e.target.value='';if(!f)return;
  if(!/\.js$/i.test(f.name)){tip('Pick a .js mod file');return}
  if(f.size>262144){tip('Mod files can be up to 256 KB');return}
  const r=new FileReader();r.onload=()=>{const m={id:'m'+Date.now().toString(36)+Math.random().toString(36).slice(2,5),name:f.name.replace(/\.js$/i,'').slice(0,32)||'My mod',code:String(r.result||'').slice(0,262144),on:true};
    userMods.push(m);saveUserMods();activateMod(m);renderMods();tip(m.name+(m._err?' hit an error: '+m._err:' loaded'))};r.readAsText(f)};

/* ============================ uploaded skins ============================ */
// Standard 64 × 64 player skin layout. Each part is [u, v, width, height, depth] in pixels;
// overlay parts (hat, jacket, sleeves, trousers) sit just outside the base parts.
const SKL={head:[0,0,8,8,8],body:[16,16,8,12,4],armR:[40,16,4,12,4],armL:[32,48,4,12,4],legR:[0,16,4,12,4],legL:[16,48,4,12,4]};
const SKO={head:[32,0,8,8,8],body:[16,32,8,12,4],armR:[40,32,4,12,4],armL:[48,48,4,12,4],legR:[0,32,4,12,4],legL:[0,48,4,12,4]};
const SKI_RE=/^data:image\/png;base64,[A-Za-z0-9+/=]+$/;
let SKI=null,skiURL='';try{skiURL=localStorage.getItem('build:skinImg')||''}catch(e){}
// rectangles in BoxGeometry face order: +x (right), -x (left), +y (top), -y (bottom), +z (back), -z (front)
function skRects([u,v,w,h,d]){return [[u,v+d,d,h],[u+d+w,v+d,d,h],[u+d,v,w,d],[u+d+w,v,w,d],[u+2*d+w,v+d,w,h],[u+d,v+d,w,h]]}
function skinBox(w,h,d,spec,mat){const g=new THREE.BoxGeometry(w,h,d),uv=g.attributes.uv,R=skRects(spec);
  for(let f=0;f<6;f++){const [rx,ry,rw,rh]=R[f],flip=f===2||f===3;for(let k=0;k<4;k++){const i=f*4+k,a=uv.getX(i),b=uv.getY(i);
    uv.setXY(i,(rx+a*rw)/64,1-(ry+(flip?b:1-b)*rh)/64)}}
  return new THREE.Mesh(shadeGeo(g),mat)}
function hasPixels(c,[u,v,w,h,d]){const x=c.getContext('2d').getImageData(u,v,2*(w+d),h+d).data;for(let i=3;i<x.length;i+=4)if(x[i]>127)return true;return false}
// old 64 × 32 skins have no left arm or leg: mirror the right ones into place
function legacyTo64(im){const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d');g.imageSmoothingEnabled=false;g.drawImage(im,0,0,64,32);
  const mir=(sx,sy,w,h,dx,dy)=>{g.save();g.translate(dx+w,dy);g.scale(-1,1);g.drawImage(c,sx,sy,w,h,0,0,w,h);g.restore()};
  for(const [u,v,du,dv] of [[0,16,16,48],[40,16,32,48]]){mir(u+4,v,4,4,du+4,dv);mir(u+8,v,4,4,du+8,dv);
    mir(u+8,v+4,4,12,du,dv+4);mir(u+4,v+4,4,12,du+4,dv+4);mir(u,v+4,4,12,du+8,dv+4);mir(u+12,v+4,4,12,du+12,dv+4)}
  return c}
function skinCanvas(im){if(im.width===im.height*2&&im.width<=256){const k=im.width/64,t=document.createElement('canvas');t.width=64;t.height=32;
    const tg=t.getContext('2d');tg.imageSmoothingEnabled=false;tg.drawImage(im,0,0,64*k,32*k,0,0,64,32);return legacyTo64(t)}
  const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d');g.imageSmoothingEnabled=false;g.drawImage(im,0,0,64,64);return c}
function loadSkinImage(url){return new Promise(res=>{if(typeof url!=='string'||!SKI_RE.test(url)||url.length>40000)return res(null);const im=new Image();
  im.onload=()=>res(skinCanvas(im));im.onerror=()=>res(null);im.src=url})}
function skinTemplate(k){const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d'),pal=palOf(k);
  const fill=(col,x,y,w,h)=>{g.fillStyle=col;g.fillRect(x,y,w,h)};
  const part=(spec,cols)=>{const R=skRects(spec),[,,w,h,d]=spec;R.forEach((r,f)=>cols(f,r[0],r[1],r[2],r[3]))};
  part(SKL.head,(f,x,y,w,h)=>{fill('#'+k.skin,x,y,w,h);const hair=k.style!==2?'#'+k.hair:null;
    if(f===5){for(let i=0;i<64;i++){g.fillStyle=pal[+k.face[i]];g.fillRect(x+i%8,y+(i>>3),1,1)}}
    else if(hair&&(f===2||f===4))fill(hair,x,y,w,h);else if(hair&&(f===0||f===1))fill(hair,x,y,w,2+(k.style===1?4:0))});
  part(SKL.body,(f,x,y,w,h)=>fill('#'+k.shirt,x,y,w,h));
  for(const a of [SKL.armR,SKL.armL])part(a,(f,x,y,w,h)=>{fill('#'+k.skin,x,y,w,h);if(f!==3)fill('#'+k.shirt,x,y,w,f===2?h:5)});
  for(const l of [SKL.legR,SKL.legL])part(l,(f,x,y,w,h)=>{fill('#'+k.pants,x,y,w,h);if(f===3)fill('#'+k.shoes,x,y,w,h);else if(f!==2)fill('#'+k.shoes,x,y+h-2,w,2)});
  return c}
function avgColor(c,x,y,w,h){const d=c.getContext('2d').getImageData(x,y,w,h).data;let r=0,g=0,b=0,n=0;for(let i=0;i<d.length;i+=4){if(d[i+3]<128)continue;r+=d[i];g+=d[i+1];b+=d[i+2];n++}
  return n?'#'+new THREE.Color(r/n/255,g/n/255,b/n/255).getHexString():null}
function skinUploaded(c,url){SKI=c;skiURL=url;try{if(url)localStorage.setItem('build:skinImg',url);else localStorage.removeItem('build:skinImg')}catch(e){tip('The skin is too big to save in this browser')}
  skinChanged();if(room&&room.net.setSkin)room.net.setSkin(room.code,url||'').catch(e=>tip(netErr(e,'share your skin')));renderSkin()}
$('#skUpload').onclick=()=>$('#skFile').click();
$('#skFile').onchange=e=>{const f=e.target.files&&e.target.files[0];e.target.value='';if(!f)return;
  if(!/^image\/(png|jpeg|webp|gif)$/.test(f.type)){tip('Pick a PNG, JPEG, WebP or GIF image');return}if(f.size>4e6){tip('That image is bigger than 4 MB');return}
  const r=new FileReader();r.onload=()=>{const im=new Image();im.onload=()=>{const c=skinCanvas(im);
    const url=c.toDataURL('image/png');if(url.length>40000){tip('That skin has too much detail. Try a simpler 64 × 64 image.');return}
    skinUploaded(c,url);tip(im.width===64&&im.height===64?'Skin uploaded':im.width===im.height*2?'Old 64 × 32 skin uploaded and converted':'Skin uploaded (resized to 64 × 64)')};im.onerror=()=>tip('That file is not an image Build can read');im.src=r.result};r.readAsDataURL(f)};
$('#skTemplate').onclick=()=>{const c=SKI||skinTemplate(SK),a=document.createElement('a');a.download='build-skin.png';a.href=c.toDataURL('image/png');a.click();tip('Skin template saved')};
$('#skRemove').onclick=()=>{skinUploaded(null,'');tip('Back to the colour skin')};
if(skiURL)loadSkinImage(skiURL).then(c=>{if(c){SKI=c;skinChanged()}});
// multiplayer: uploaded skins travel in their own documents, fetched once per change
const skinImgs=new Map();
function onSkins(entries){if(!room)return;const seen=new Set();
  for(const [id,d] of entries){if(id===room.uid)continue;seen.add(id);const url=d&&typeof d.img==='string'?d.img:'',cur0=skinImgs.get(id);
    if(cur0&&cur0.url===url)continue;if(!url){skinImgs.delete(id);rebuildRemote(id);continue}
    skinImgs.set(id,{url,canvas:null});loadSkinImage(url).then(c=>{const e=skinImgs.get(id);if(!e||e.url!==url)return;e.canvas=c;rebuildRemote(id)})}
  for(const id of [...skinImgs.keys()])if(!seen.has(id)){skinImgs.delete(id);rebuildRemote(id)}}
function rebuildRemote(id){const r=remotes.get(id);if(!r)return;disposeAvatar(r.av);const e=skinImgs.get(id);
  r.av=makeAvatar(r.name,id,decSkin(r.sk),scene,e&&e.canvas);r.av.g.visible=r.vis}

/* ============================ menus ============================ */
const OVERLAYS=['title','sp','mp','settings','help','pause','inv','contest','skin','mods','createW','packs','tablet'];
let locked=false,dragMode=false,lockGrace=0;const cvs=renderer.domElement;
function show(id){for(const o of OVERLAYS)$('#'+o).classList.toggle('hide',o!==id);screen=id;
  const playing=!id;mode=playing?'play':inGame?'paused':'title';
  $('#hud').classList.toggle('hide',!inGame);$('#hotbar').classList.toggle('hide',!inGame||(id&&id!=='inv'));
  if(id&&locked)document.exitPointerLock();
  if(id==='settings')renderSettings();if(id==='mp')renderMP();if(id==='pause')renderPause();if(id==='inv')buildPalette();if(id==='sp')renderSP();if(id==='contest')renderContest();if(id==='skin')renderSkin();if(id==='mods')renderMods();if(id==='packs')renderPacks();
  const f=id&&$('#'+id+' button:not(:disabled)');if(f&&id!=='inv')f.focus({preventScroll:true})}
function back(){show(inGame?'pause':'title')}
function lockFail(){if(mode==='play'&&!dragMode){dragMode=true;tip('Drag the mouse to look around')}}
function requestLock(){const fail=()=>{try{const p=cvs.requestPointerLock();if(p&&p.catch)p.catch(lockFail)}catch(e){lockFail()}};
  try{const p=cvs.requestPointerLock({unadjustedMovement:true});if(p&&p.catch)p.catch(fail)}catch(e){fail()}}
function resume(){initAudio();show(null);requestLock()}
document.addEventListener('pointerlockchange',()=>{locked=document.pointerLockElement===cvs;if(locked){dragMode=false;lockGrace=3}
  if(!locked&&mode==='play'&&!dragMode)show('pause')});
document.addEventListener('pointerlockerror',lockFail);
document.addEventListener('click',e=>{const b=e.target.closest('[data-go]');if(!b)return;initAudio();sfx.click();const g=b.dataset.go;g==='back'?back():show(g)});

function startGame(kind,opts){opts=opts||{};leaveRoom(true);leaveVisit();clearEntities();structures={...ALL_STRUCTS,...(opts.structures||{})};spawnPt=null;deco.clear();P.armor=[0,0,0,0];
  if(kind==='continue'&&loadSP(opts.id)){}
  else{setSeed(Number.isInteger(opts.seed)&&opts.seed>0?opts.seed:randSeed());
    kind=kind==='flat'?'flat':'island';curWorld={id:'w'+Date.now().toString(36)+Math.random().toString(36).slice(2,6),name:str(opts.name,24)||'New world'};
    if(opts.inf){infGenerate(kind);blasted=0;spawnAt(C+.5,C+6.5);naturalMobs(kind==='flat'?6:10);infVillagers()}
    else if(kind==='island'){generate();blasted=0;spawnAt(C+.5,C+6.5);naturalMobs(10);spawnVillagers()}else{flatWorld();blasted=0;spawnAt(C+.5,C+6.5);naturalMobs(6);spawnVillagers()}}
  structures={...ALL_STRUCTS};
  dirtyAll();undo=[];lastBoomAct=null;inGame=true;resume();try{localStorage.setItem('build:hasWorld','1')}catch(e){}saveSP()}
function spawnAt(x,z){let y=H-1;while(y>0&&!get(Math.floor(x),y-1,Math.floor(z)))y--;Object.assign(P,{x,y,z,vx:0,vy:0,vz:0,yaw:0,pitch:-.12,fly:false})}
function quitToTitle(){saveSP();leaveRoom(true);leaveVisit();inGame=false;clearEntities();setSeed(0);generate();dirtyAll();undo=[];show('title')}
function renderSP(){importLegacySave();$('#spContinue').disabled=!listWorlds().some(w=>w.size===W);
  $('#spNote').textContent=$('#spContinue').disabled?'Create a world below. Every world saves to this browser’s cache automatically as you play.':'Every world saves to this browser’s cache automatically as you play. Your worlds are listed below.';
  renderWorlds()}
$('#spContinue').onclick=()=>startGame('continue');
for(const [b,k] of [['#spIsland','island'],['#spFlat','flat']])$(b).onclick=()=>openCreate(k);

/* ---------- create world: pick the level data before the world opens ---------- */
function openCreate(type){$('#cwType').value=type;$('#cwSize').value=W;$('#cwName').value='';for(const k of ['cwVillage','cwCity','cwCastle','cwExtra'])$('#'+k).checked=true;$('#cwInf').checked=false;$('#cwSeed').value='';show('createW');setTimeout(()=>$('#cwName').focus(),0)}
$('#cwCreate').onclick=()=>{const name=$('#cwName').value.trim().slice(0,24)||'New world',type=$('#cwType').value==='flat'?'flat':'island',size=+$('#cwSize').value,
    structures={village:$('#cwVillage').checked,city:$('#cwCity').checked,castle:$('#cwCastle').checked,extra:$('#cwExtra').checked},inf=$('#cwInf').checked,seed=seedFrom($('#cwSeed').value);
  if(size!==W){S.worldSize=size;saveS();try{localStorage.setItem('build:pendCreate',JSON.stringify({type,name,structures,inf,seed}))}catch(e){}
    tip('Loading a '+size+' × '+size+' world…');setTimeout(()=>{location.href=location.pathname+(LOCALNET?'?net=local':'')},400);return}
  startGame(type,{name,structures,inf,seed})};
$('#cwDice').onclick=()=>{$('#cwSeed').value=String(randSeed())};

/* ---------- saved worlds: play, export to a file, or delete ---------- */
function renderWorlds(){const box=$('#worldList');box.textContent='';const l=listWorlds().sort((a,b)=>(b.at||0)-(a.at||0));
  if(!l.length){box.append(el('p','note','No saved worlds yet. New worlds save in this browser automatically.'));return}
  for(const w of l){const r=el('div','room'),m=el('div','meta');
    m.append(el('b',null,str(w.name,24)||'World'),el('span','note',`${w.size} × ${w.size}${w.size!==W?' · switch World size in Settings to play':''} · saved ${new Date(w.at||0).toLocaleString()}`));
    const acts=el('div','acts'),play=el('button','sbtn','Play');play.disabled=w.size!==W;play.onclick=()=>startGame('continue',{id:w.id});
    const ex=el('button','sbtn ghost','Export');ex.onclick=()=>{const d=loadWorldFile(w.id);if(!d)return;const a=document.createElement('a');
      a.download=(str(w.name,24)||'world').replace(/[^\w-]+/g,'_')+'.buildworld.json';a.href='data:application/json,'+encodeURIComponent(JSON.stringify(d));a.click();tip('World file saved')};
    const del=el('button','sbtn danger','Delete');del.onclick=()=>{if(del.dataset.sure){try{localStorage.removeItem('build:world:'+w.id)}catch(e){}
        saveWorldList(listWorlds().filter(x=>x.id!==w.id));if(curWorld&&curWorld.id===w.id)curWorld=null;renderWorlds()}
      else{del.dataset.sure=1;del.textContent='Sure?';setTimeout(()=>{del.textContent='Delete';delete del.dataset.sure},2500)}};
    acts.append(play,ex,del);r.append(m,acts);box.append(r)}}
$('#wImport').onclick=()=>$('#wFile').click();
$('#wFile').onchange=e=>{const f=e.target.files[0];e.target.value='';if(!f)return;const r=new FileReader();
  r.onload=()=>{let d=null;try{d=JSON.parse(String(r.result||''))}catch(_){}
    if(!d||d.v!==3||!SIZES.includes(d.size)||typeof d.w!=='string'||!d.w){tip('That is not a Build world file');return}
    const id='w'+Date.now().toString(36);try{localStorage.setItem('build:world:'+id,JSON.stringify(d))}catch(_){tip('Not enough space to import this world');return}
    const l=listWorlds();l.unshift({id,name:str(d.name,24)||'Imported world',size:d.size,at:Date.now()});saveWorldList(l);renderWorlds();tip('World imported')};r.readAsText(f)};
$('#resume').onclick=resume;$('#invClose').onclick=resume;
$('#quit').onclick=quitToTitle;
function renderPause(){$('#quit').textContent=room?'Leave room':visiting?'Leave and quit to title':'Save and quit to title';
  const r=$('#roomBox');r.classList.toggle('hide',!room);if(!room)return;
  $('#roomName').textContent=str(room.d&&room.d.name,40)||'Room';$('#roomCode').textContent=room.code;
  $('#roomHost').classList.toggle('hide',!room.host);$('#lockBtn').textContent=room.d&&room.d.lock?'Let everyone build':'Only I can build';
  $('#pubBtn').textContent=room.d&&room.d.pub?'Hide from the room list':'Show in the room list';renderPlayerList($('#roomPlayers'))}

/* ============================ settings ============================ */
const SET=[['Explosions'],
  ['pixels','toggle','Separate pixels in explosions','Blocks burst into their texture pixels, which fly and pile up.'],
  ['pixelSize','select','Pixel detail',[[8,'8 × 8 × 8 per block'],[16,'16 × 16 × 16'],[32,'32 × 32 × 32'],[64,'64 × 64 × 64 (extreme)']]],
  ['pixelAmount','select','Most pixels at once',[[0,'15,000 (fast)'],[1,'40,000'],[2,'80,000'],[3,'150,000 (needs a strong GPU)']]],
  ['rubble','toggle','Rubble lands as blocks','Some blasted blocks land and stay. Undo removes them too.'],
  ['shake','toggle','Screen shake'],
  ['Physics'],['physics','toggle','Buildings collapse','Blocks with nothing holding them up fall down in one piece and crash.'],['water','toggle','Water flows','Water pours down and spreads into holes next to it.'],
  ['Controls'],['sens','range','Mouse sensitivity',[.2,3,.05]],['invert','toggle','Invert mouse Y'],['autojump','toggle','Auto-jump','Walk into a block and you hop up automatically.'],
  ['Video'],['shadows','toggle','Sun shadows','Blocks, trees and buildings cast soft shadows from the sun and moon.'],['rt','select','Ray tracing',[[0,'Off'],[1,'On: shadows, occlusion and glow'],[2,'On, high quality (needs a strong GPU)']]],['fov','range','Field of view',[55,110,1]],['bob','toggle','View bobbing'],['hand','toggle','Show hand'],
  ['resScale','range','Resolution scale',[.5,2,.25]],['fog','select','Render distance',[[0,'Short'],[1,'Normal'],[2,'Far'],[3,'Maximum']]],['bright','range','Brightness',[.5,1.5,.05]],['clouds','toggle','Clouds'],
  ['World'],['weather','toggle','Weather','Rain, snow in snowy places, and thunderstorms whose lightning can set off TNT. /weather changes it.'],['worldSize','select','World size',[[128,'Normal (128 × 128)'],[256,'Big (256 × 256)'],[384,'Huge (384 × 384, needs a strong computer)']]],['mobs','toggle','Animals roam new worlds','Boars, ducks, fluffs and mosslings. Spawn eggs in the palette always work.'],['voices','toggle','Villager voices','Villagers talk out loud with your browser’s text to speech.'],['daycycle','toggle','Day and night cycle'],['time','range','Time of day',[0,1,.01]],
  ['Sound'],['volume','range','Volume',[0,1,.01]],
  ['Player'],['name','text','Nickname','Shown above your head in multiplayer when you are not signed in with PIXLECT.']];
function renderSettings(){const box=$('#setList');box.textContent='';
  for(const s of SET){if(s.length===1){box.append(el('h3',null,s[0]));continue}const [k,type,label,extra]=s,row=el('label','set');
    const name=el('span','sl',label);row.append(name);let input;
    if(type==='toggle'){input=el('input');input.type='checkbox';input.checked=!!S[k];input.onchange=()=>{S[k]=input.checked;applyS(k)}}
    else if(type==='select'){input=el('select');for(const [v,t] of extra){const o=el('option',null,t);o.value=v;if(S[k]===v)o.selected=true;input.append(o)}input.onchange=()=>{S[k]=+input.value;applyS(k)}}
    else if(type==='range'){input=el('input');input.type='range';[input.min,input.max,input.step]=extra;const v=el('span','sv');
      const val=()=>k==='time'?clockText(S[k]):k==='volume'?Math.round(S[k]*100)+'%':k==='sens'?S[k].toFixed(2)+'×':k==='resScale'||k==='bright'?Math.round(S[k]*100)+'%':S[k]+'°';
      if(k==='time')S.time=tod;input.value=S[k];v.textContent=val();input.oninput=()=>{S[k]=+input.value;v.textContent=val();applyS(k)};row.append(input,v);input=null}
    else{input=el('input');input.type='text';input.maxLength=24;input.value=S[k];input.onchange=()=>{S[k]=input.value.trim().slice(0,24)||DEF.name||S[k];applyS(k)}}
    if(input)row.append(input);if(typeof extra==='string')row.append(el('small','sd',extra));box.append(row)}}
const clockText=t=>{const m=Math.round(((t*24+6)%24)*60);return String(Math.floor(m/60)%24).padStart(2,'0')+':'+String(m%60).padStart(2,'0')};
function applyS(k){if(k==='rt'&&S.rt&&!RT.ok){S.rt=0;saveS();tip(RT_OFF());renderSettings();return}if(k==='worldSize'){saveS();saveSP();tip('Loading a '+S.worldSize+' × '+S.worldSize+' world…');setTimeout(()=>{location.href=location.pathname+(LOCALNET?'?net=local':'')},400);return}if(k==='volume'&&master)master.gain.value=S.volume;if(k==='time')tod=S.time;if(k==='pixelAmount'&&pnext>=pixBudget())pnext=0;
  if(k==='resScale')renderer.setPixelRatio(Math.min(devicePixelRatio,1.5)*S.resScale);
  if(k==='fog'){const f=[[36,85],[50,125],[95,260],[150,560]][S.fog]||[50,125];scene.fog.near=f[0];scene.fog.far=f[1]}
  if(k==='clouds')for(const c of clouds)c.visible=S.clouds;
  if(k==='bright')renderer.domElement.style.filter=Math.abs(S.bright-1)<.01?'':`brightness(${S.bright})`;
  if(k==='pack')applyPack();
  if(k==='name'&&selfAv){disposeAvatar(selfAv);selfAv=null}saveS()}
$('#setReset').onclick=()=>{const n=S.name;Object.assign(S,DEF,{name:n});saveS();applyS('volume');tod=S.time;renderSettings();tip('Settings reset')};

/* ============================ resource packs ============================ */
// A pack recolours every block texture (a per-pixel filter over the atlas).
const PACKS=[['default','Default',null],
  ['pastel','Pastel',c=>{const l=(c[0]+c[1]+c[2])/3;return [c[0]*.55+l*.45+24,c[1]*.55+l*.45+24,c[2]*.55+l*.45+24]}],
  ['noir','Noir',c=>{const l=(c[0]+c[1]+c[2])/3;return [l,l,l]}],
  ['golden','Golden hour',c=>[Math.min(255,c[0]*1.18+10),c[1],c[2]*.72]],
  ['invert','Negative',c=>[255-c[0],255-c[1],255-c[2]]]];
let atlasSnap=null,baseAvg=null;
function applyPack(){if(!atlasSnap){atlasSnap=document.createElement('canvas');atlasSnap.width=AW;atlasSnap.height=AH;
    atlasSnap.getContext('2d').drawImage(atlas,0,0);baseAvg=tileAvg.map(a=>a.slice())}
  const p=PACKS.find(x=>x[0]===S.pack)||PACKS[0],f=p[2],g=atlas.getContext('2d');
  g.clearRect(0,0,AW,AH);
  if(!f)g.drawImage(atlasSnap,0,0);
  else{const img=atlasSnap.getContext('2d').getImageData(0,0,AW,AH),d=img.data;
    for(let i=0;i<d.length;i+=4){if(!d[i+3])continue;const c=f([d[i],d[i+1],d[i+2]]);d[i]=cl(c[0]);d[i+1]=cl(c[1]);d[i+2]=cl(c[2])}
    g.putImageData(img,0,0)}
  tex.needsUpdate=true;
  for(let i=0;i<tileAvg.length;i++){const a=baseAvg[i];tileAvg[i]=f?f([a[0]*255,a[1]*255,a[2]*255]).map(v=>cl(v)/255):[a[0],a[1],a[2]]}
  for(const k in iconCache)delete iconCache[k];drawHotbar()}
function renderPacks(){const box=$('#packList');box.textContent='';
  for(const [id,name] of PACKS){const b=el('button','sbtn'+(S.pack===id?' on':' ghost'),name);
    b.onclick=()=>{S.pack=id;saveS();applyPack();renderPacks();tip(name+' resource pack on')};box.append(b)}}

/* ============================ skin editor ============================ */
let skR=null,skScene,skCam,skAv=null,skYaw=.5,skPaint=0,skDrag=null;
function skinChanged(){saveSkin();applySkinToHand();if(selfAv){disposeAvatar(selfAv);selfAv=null}
  if(skAv){disposeAvatar(skAv);skAv=null}drawFaceGrid();drawPal()}
function renderSkin(){if(!skR){const c=$('#skPrev');skR=new THREE.WebGLRenderer({canvas:c,antialias:true,alpha:true});skR.setPixelRatio(Math.min(devicePixelRatio,2));
    skScene=new THREE.Scene();skScene.add(new THREE.AmbientLight(0xffffff,1));skCam=new THREE.PerspectiveCamera(32,c.width/c.height,.1,20);skCam.position.set(0,1.05,4.2);skCam.lookAt(0,.95,0);
    c.addEventListener('pointerdown',e=>{skDrag=e.clientX;c.setPointerCapture(e.pointerId)});
    c.addEventListener('pointermove',e=>{if(skDrag!=null){skYaw+=(e.clientX-skDrag)*.012;skDrag=e.clientX}});
    c.addEventListener('pointerup',()=>{skDrag=null})}
  const box=$('#skColors');box.textContent='';
  for(const [k,label] of SKIN_PARTS){const l=el('label','skc'),i=el('input');i.type='color';i.value='#'+SK[k];
    i.oninput=()=>{SK[k]=i.value.slice(1).toLowerCase();skinChanged()};l.append(i,el('span',null,label));box.append(l)}
  const st=$('#skStyles');st.textContent='';HAIR_STYLES.forEach((n,i)=>{const b=el('button','sbtn'+(SK.style===i?' on':' ghost'),n);b.onclick=()=>{SK.style=i;skinChanged();renderSkin()};st.append(b)});
  drawFaceGrid();drawPal();
  $('#skUpNote').textContent=SKI?'You are wearing an uploaded skin. The colours and face below come back when you remove it.':'Upload a 64 × 64 PNG skin. Download the template to see where each part goes.';
  $('#skRemove').classList.toggle('hide',!SKI);$('#skTemplate').textContent=SKI?'Download my skin':'Download template'}
function drawPal(){const p=$('#skPal');p.textContent='';const pal=palOf(SK),names=['Skin','Hair','Eyes','White','Mouth','Dark','Blush','Shirt'];
  pal.forEach((c,i)=>{const b=el('button','sw'+(i===skPaint?' on':''));b.style.background=c;b.title=names[i];b.setAttribute('aria-label','Paint with '+names[i]);
    b.onclick=()=>{skPaint=i;drawPal()};p.append(b)})}
function drawFaceGrid(){const g=$('#skFace');if(!g.children.length){for(let i=0;i<64;i++){const d=el('div','px');d.dataset.i=i;g.append(d)}
    let down=false;const paint=e=>{const d=e.target.closest('.px');if(!d)return;const i=+d.dataset.i;if(SK.face[i]===String(skPaint))return;
      SK.face=SK.face.slice(0,i)+skPaint+SK.face.slice(i+1);skinChanged()};
    g.addEventListener('pointerdown',e=>{down=true;paint(e)});g.addEventListener('pointerover',e=>{if(down)paint(e)});addEventListener('pointerup',()=>down=false)}
  const pal=palOf(SK);[...g.children].forEach((d,i)=>{d.style.background=pal[+SK.face[i]]})}
function drawSkinPreview(dt){if(!skR)return;if(!skAv){skAv=makeAvatar('','preview',SK,skScene,SKI);skAv.g.scale.setScalar(1);setAvatarHeld(skAv,slots[sel])}
  if(skDrag==null)skYaw+=dt*.6;skAv.g.rotation.y=skYaw;animAvatar(skAv,dt,1.2,0,false);skR.render(skScene,skCam)}
$('#skRandom').onclick=()=>{SK=randomSkin();skinChanged();renderSkin()};
$('#skReset').onclick=()=>{SK={...SKIN_DEF};skinChanged();renderSkin()};
applySkinToHand();

/* ============================ input ============================ */
const keys={};let lastSpace=0,photoMode=false;const REACH=6;
addEventListener('keydown',e=>{
  if(e.target.matches&&e.target.matches('input,select,textarea')){
    if(e.target.id==='chatIn'){if(e.code==='Enter'){sendChat(e.target.value);e.target.value='';closeChat()}else if(e.code==='Escape')closeChat();return}
    if(e.code==='Escape'){e.target.blur();back()}return}
  if(e.code==='Space'||e.code.startsWith('Arrow')||e.code==='Tab'||e.code==='F5'||e.code==='F1'||e.code==='Slash')e.preventDefault();keys[e.code]=true;if(e.repeat)return;
  if(e.code==='Tab'){$('#plist').classList.toggle('hide',!(room&&mode==='play'));renderPlayerList($('#plistBody'));return}
  if(e.code.startsWith('Digit')&&(mode==='play'||screen==='inv')){const n=+e.code.slice(5);if(n>=1)select(n-1);return}
  if(screen==='inv'){if(e.code==='KeyE'||e.code==='Escape')resume();return}
  if(screen==='tablet'){if(e.code==='Escape'||e.code==='KeyE')resume();else if(e.code==='ArrowLeft')bpStep(-1);else if(e.code==='ArrowRight')bpStep(1);return}
  if(screen&&screen!=='title'&&screen!=='pause'&&e.code==='Escape'){back();return}
  if(screen==='pause'&&e.code==='Enter'&&document.activeElement===document.body){resume();return}
  if(mode!=='play')return;
  switch(e.code){
    case 'KeyE':show('inv');break;
    case 'KeyC':show('contest');break;
    case 'Enter':openChat();break;
    case 'Slash':openChat('/');break;
    case 'KeyV':if(visiting)toggleVote(visiting.id);else tip('Visit a build from the contest (C) to vote for it');break;
    case 'KeyH':if(visiting){goHome()}break;
    case 'Escape':if(dragMode)show('pause');break;
    case 'KeyQ':if(driving){exitCar();tip('Out of the car')}else{const c=nearestCar(3.2);if(c)enterCar(c);else tip('Walk up to a car and press Q to get in')}break;
    case 'KeyW':{const t=now();if(t-lastW<.3)sprintW=true;lastW=t;break}// double-tap W to sprint
    case 'Space':{if(driving||slots[sel]===JETPACK)break;const t=now();if(t-lastSpace<.3){P.fly=!P.fly;P.vy=0;tip(P.fly?'Flying':'Walking');lastSpace=0}else lastSpace=t;break}
    case 'KeyF':{const h=raycast(60);swing();if(!h||!ignite(h.x,h.y,h.z))tip('Aim at a TNT block to light it');break}
    case 'KeyT':if(canEdit())rain();break;
    case 'KeyB':if(canEdit())detonateAll();break;
    case 'KeyZ':doUndo();break;
    case 'KeyG':setShape((placeMode+1)%3);break;
    case 'KeyX':S.pixels=!S.pixels;saveS();tip(S.pixels?'Pixel explosions on':'Pixel explosions off: blocks fly whole');break;
    case 'KeyR':S.rubble=!S.rubble;saveS();tip(S.rubble?'Rubble lands as blocks':'Rubble crumbles away');break;
    case 'F5':case 'KeyO':view=(view+1)%3;tip(['First person','Third person','Front view'][view]);break;
    case 'F1':photoMode=!photoMode;document.body.classList.toggle('photo',photoMode);tip(photoMode?'Photo mode: press F1 to bring the interface back':'Photo mode off');break;
    case 'F2':screenshot();break;
    case 'KeyY':if(!RT.ok){tip(RT_OFF());break}S.rt=S.rt?0:1;saveS();tip(S.rt?'Ray tracing on':'Ray tracing off');break;
    case 'BracketLeft':brush=Math.max(0,brush-1);tip(`Brush ${brush*2+1}×${brush*2+1}`);break;
    case 'BracketRight':brush=Math.min(2,brush+1);tip(`Brush ${brush*2+1}×${brush*2+1}`);break;
  }});
addEventListener('keyup',e=>{keys[e.code]=false;if(e.code==='Tab')$('#plist').classList.add('hide')});
addEventListener('blur',()=>{for(const k in keys)keys[k]=false;held=-1});
addEventListener('wheel',e=>{if(mode==='play'||screen==='inv')select(sel+(e.deltaY>0?1:-1))},{passive:true});
cvs.addEventListener('contextmenu',e=>e.preventDefault());
let held=-1,holdT=0,downX=0,downY=0,dragging=false;
cvs.addEventListener('mousedown',e=>{if(mode==='chat'){closeChat();return}if(mode!=='play')return;
  if(!locked&&!dragMode){requestLock();return}
  if(dragMode){requestLock();downX=e.clientX;downY=e.clientY;dragging=false;held=e.button;return}
  act(e.button);held=e.button;holdT=slots[sel]===BLASTER?.08:.28;e.preventDefault()});
addEventListener('mouseup',e=>{if(dragMode&&mode==='play'&&held===e.button&&!dragging)act(e.button);held=-1});
// The camera "warp": with pointer lock some browsers report one huge movementX/Y spike
// (right after locking, or at random on Windows). Skip the first events after a lock
// and any single jump that is too large to be a real hand movement.
addEventListener('mousemove',e=>{if(mode!=='play')return;let mx=0,my=0;
  if(locked){if(lockGrace>0){lockGrace--;return}mx=e.movementX;my=e.movementY;
    if(!Number.isFinite(mx)||!Number.isFinite(my)||Math.abs(mx)>300||Math.abs(my)>300)return}
  else if(dragMode&&held>=0){if(Math.abs(e.clientX-downX)+Math.abs(e.clientY-downY)>5)dragging=true;
    if(dragging){mx=clamp(e.movementX,-120,120)*1.6;my=clamp(e.movementY,-120,120)*1.6}}
  else return;
  const k=.0024*S.sens;if(driving){camOff=clamp(camOff-mx*k,-3,3);return}swayX=clamp(swayX+mx*.5,-40,40);swayY=clamp(swayY+my*.5,-40,40);
  P.yaw-=mx*k;P.pitch=clamp(P.pitch-(S.invert?-my:my)*k,-1.55,1.55)});

function brushCells(x,y,z,f){for(let dy=-brush;dy<=brush;dy++)for(let dz=-brush;dz<=brush;dz++)for(let dx=-brush;dx<=brush;dx++)f(x+dx,y+dy,z+dz)}
function placeShape(h){if(placeMode===1){if(h.ny===1)return 1;if(h.ny===-1)return 2;return h.hy-Math.floor(h.hy)>.5?2:1}
  if(placeMode===2){if(h.nx)return h.nx<0?4:3;if(h.nz)return h.nz<0?6:5;_d.copy(LOOK);
    return Math.abs(_d.x)>Math.abs(_d.z)?(_d.x>0?4:3):(_d.z>0?6:5)}return 0}
function act(btn,repeat){const h=target,item=slots[sel];swing();
  if(driving)return;
  if(btn===2&&!repeat){const ch=rayCar(5);if(ch&&(!h||ch.t<h.t)){enterCar(ch.c);return}const mh=rayMob(4.5);if(mh&&mh.m.t===4&&(!h||mh.t<h.t)){const it=slots[sel],give=isBlock(it)||isEgg(it)||it===FIREWORK;speak(mh.m,give?'gift':Math.random()<.3?'hello':'chat',true);if(give)for(let k=0;k<10;k++)spawnChip(mh.m.x,mh.m.y+1.4,mh.m.z,(Math.random()-.5)*3,2+Math.random()*2,(Math.random()-.5)*3,1,.85,.3,.8,.06,6);return}}
  if(!itemOn(item)){tip('That mod is switched off in the Mods menu');return}
  if(item===LAUNCHER){if(btn!==1&&canEdit())launch();return}
  if(item===BLASTER){if(btn!==1)fireBlaster();return}
  if(item===ROCKETL){if(btn!==1)fireRocket();return}
  if(item===FIREWORK){if(btn!==1)useFirework(h);return}
  if(item===TABLET){if(repeat)return;if(btn===2&&bpPick&&h)placeBlueprint(h);else if(btn!==1)openTablet();return}
  if(item===JETPACK){if(!repeat)tip('Hold Space to fly with the jetpack');return}
  if(item===CAR){if(repeat)return;const ch=rayCar(5);
    if(btn===0&&ch&&(!h||ch.t<h.t)){removeCar(ch.c);sfx.brk();tip('Car picked up');return}
    if(btn===2&&h){if(!canEdit())return;const c=spawnCar(h.x+h.nx+.5,h.y+h.ny+(h.ny<0?-1.5:0),h.z+h.nz+.5,P.yaw);if(c){sfx.place();tip('Right click the car or press Q to get in')}}return}
  if(btn===0&&!repeat){const mh=rayMob(4.5);if(mh&&(!h||mh.t<h.t)){if(mh.m.t===4||mh.m.t===5)angerGuards(mh.m);hurtMob(mh.m,LOOK,swordDmg(item));if(isSword(item))noise('highpass',2000,5000,.05,.08);return}}
  if(isArmor(item)&&btn===2&&!repeat&&!(h&&(h.id===STAND||h.id===STANDTOP||h.id===FRAME))){const p=(item-ARMOR0)&3;P.armor[p]=P.armor[p]===item?0:item;
    tip(P.armor[p]?'You put on the '+itemName(item).toLowerCase():'You took off the '+itemName(item).toLowerCase());sfx.place();return}
  if(isEgg(item)&&btn===2){if(h&&!repeat){const y=h.y+h.ny+(h.ny<0?-.9:0);spawnMob(item-EGG0,h.x+h.nx+.5,y,h.z+h.nz+.5);sfx.place();
      for(let k=0;k<8;k++)spawnSmoke(h.x+h.nx+.5+(Math.random()-.5),y+.3,h.z+h.nz+.5+(Math.random()-.5),.5,.7,.5,1)}return}
  if(!h)return;
  if(btn===1){const id=h.id===DOORTOP?DOOR:h.id===STANDTOP?STAND:h.id;if(!B[id].noPick){slots[sel]=id;drawHotbar();tip(itemName(id))}return}
  if(btn===2&&!repeat&&B[h.id].door){if(canEdit())toggleDoor(h.x,h.y,h.z);return}
  if(btn===2&&!repeat&&B[h.id].bed){sleepIn(h.x,h.y,h.z);return}
  if(btn===2&&!repeat&&h.id===FRAME){useFrame(h.x,h.y,h.z,item);return}
  if(btn===2&&!repeat&&(h.id===STAND||h.id===STANDTOP)){useStand(h.x,h.y,h.z,item);return}
  if(btn===2&&(isSword(item)||isArmor(item)))return;
  if(item===LIGHTER){if(!ignite(h.x,h.y,h.z))tip(btn===0?'The lighter only lights TNT':'Pick a block from the hotbar to build');return}
  if(!canEdit())return;
  if(btn===0){begin();const n=brush?2:9,many=(brush*2+1)**3;
    brushCells(h.x,h.y,h.z,(x,y,z)=>{const id=get(x,y,z);if(id&&!B[id].unbreakable&&y>0){const sh=shp(x,y,z);setBlock(x,y,z,0);
      const pr=PAIR[id];if(pr&&get(x,y+pr[1],z)===pr[0])setBlock(x,y+pr[1],z,0);// a door or stand goes as a whole
      if(S.pixels)shatter(x,y,z,id,sh,null,0,Math.floor(pixBudget()*.5/many));else chipsOf(x+.5,y+.5,z+.5,id,n,3.5,2)}});
    if(cur.size)sfx.brk();end()}
  else if(btn===2){
    // stack a matching slab onto a half slab to make a full block
    const hs=shp(h.x,h.y,h.z);
    if(isBlock(item)&&h.id===item&&placeMode&&((hs===1&&h.ny===1)||(hs===2&&h.ny===-1)||(hs===3&&h.nx===1)||(hs===4&&h.nx===-1)||(hs===5&&h.nz===1)||(hs===6&&h.nz===-1))){
      begin();setBlock(h.x,h.y,h.z,item,cur,0);sfx.place();end();return}
    if(FURN[item]!=null){placeFurn(item,h);return}
    const px=h.x+h.nx,py=h.y+h.ny,pz=h.z+h.nz,sh=placeShape(h);begin();
    brushCells(px,py,pz,(x,y,z)=>{if(inb(x,y,z)&&(!get(x,y,z)||get(x,y,z)===WATER)&&!hitsPlayer(x,y,z,sh)){setBlock(x,y,z,item,cur,sh);
      for(let k=0;k<(brush?1:5);k++)spawnChip(x+.5+(Math.random()-.5)*1.1,y+.05,z+.5+(Math.random()-.5)*1.1,(Math.random()-.5)*1.2,.6+Math.random(),(Math.random()-.5)*1.2,.85,.85,.82,.35+Math.random()*.3,.07,2)}});
    if(cur.size)sfx.place();end()}}
// doors, beds, tables and chairs: one at a time, turned to face you
const FURN={[DOOR]:7,[BED]:15,[TABLE]:16,[CHAIR]:17,[FRAME]:21,[STAND]:25,[SOFA]:27,[COFFEE]:31,[FLAMP]:32,[PLANT]:33,[RUG]:34,[TV]:35,[LANTERN]:39,[FLOWER_R]:40,[FLOWER_Y]:40};
const PAIR={[DOOR]:[DOORTOP,1],[DOORTOP]:[DOOR,-1],[STAND]:[STANDTOP,1],[STANDTOP]:[STAND,-1]};
function facing(){_d.copy(LOOK);return Math.abs(_d.x)>Math.abs(_d.z)?(_d.x>0?1:0):(_d.z>0?3:2)}// the side you look toward: 0 -x, 1 +x, 2 -z, 3 +z
function placeFurn(id,h){const x=h.x+h.nx,y=h.y+h.ny,z=h.z+h.nz,f=facing(),sh=id===DOOR?7+(f^1):id===CHAIR?17+f:id===SOFA?27+f:id===TV?35+(f^1):id===FRAME?21+(h.nx>0?0:h.nx<0?1:h.nz>0?2:3):FURN[id];
  if(id===FRAME&&h.ny){tip('Item frames go on walls');return}
  const free=(x,y,z)=>inb(x,y,z)&&(!get(x,y,z)||get(x,y,z)===WATER)&&!hitsPlayer(x,y,z,sh);
  const tall=id===DOOR||id===STAND;
  if(!free(x,y,z)||(tall&&!free(x,y+1,z))){tip(tall?'That needs two free blocks of space':'No room there');return}
  begin();setBlock(x,y,z,id,cur,sh);if(tall)setBlock(x,y+1,z,id===DOOR?DOORTOP:STANDTOP,cur,id===DOOR?sh:26);sfx.place();end();
  const hint={[DOOR]:'Right click the door to open it',[BED]:'Right click the bed to sleep',[FRAME]:'Right click the frame with an item to show it',[STAND]:'Right click the stand with armour to dress it'}[id];if(hint)tip(hint)}
function toggleDoor(x,y,z){if(get(x,y,z)===DOORTOP&&get(x,y-1,z)===DOOR)y--;const id=get(x,y,z),s=shp(x,y,z);if(s<7||s>14)return;const ns=s<11?s+4:s-4;
  begin();setBlock(x,y,z,id,cur,ns);if(id===DOOR&&get(x,y+1,z)===DOORTOP)setBlock(x,y+1,z,DOORTOP,cur,ns);end();
  tone('square',s<11?240:180,s<11?150:120,.05,.09);noise('lowpass',900,300,.05,.08)}
// beds: sleep through the night, and fall back to the bed instead of spawn
let spawnPt=null;
function sleepIn(x,y,z){spawnPt={x:x+.5,y:y+.6,z:z+.5};
  if(Math.sin(tod*Math.PI*2)<0){tod=.02;flashV=1;tip('Good morning! This bed is your respawn point now.')}else tip('Respawn point set. You can only sleep at night.');sfx.click()}
function respawn(){const s=spawnPt;if(s&&(s.free||get(Math.floor(s.x),Math.floor(s.y),Math.floor(s.z))===BED)){Object.assign(P,{x:s.x,y:s.y,z:s.z,vx:0,vy:0,vz:0,fly:false});return}spawnAt(C+.5,C+6.5)}
function launch(){_d.copy(LOOK);const o=EYE;chainAct();
  spawnLit(o.x+_d.x*1.2,o.y+_d.y*1.2-.2,o.z+_d.z*1.2,TNT,2.2,_d.x*26+P.vx,_d.y*26+4+P.vy*.5,_d.z*26+P.vz,cur,8);
  lastBoomT=now()+2.2;cur=null;sfx.launch();P.vx-=_d.x*2;P.vz-=_d.z*2}
function rain(){const h=raycast(80);_d.copy(LOOK);
  const tx=h?h.x+.5:P.x+_d.x*20,tz=h?h.z+.5:P.z+_d.z*20,ty=h?h.y:FLAT;
  for(let i=0;i<14;i++)spawnLit(tx+(Math.random()-.5)*14,Math.min(H+12,ty+26+Math.random()*12),tz+(Math.random()-.5)*14,Math.random()<.12?MEGA:TNT,3.5+Math.random()*2,0,0,0,null,6);
  tip('TNT rain incoming');sfx.fuse()}
function detonateAll(){const list=[];
  for(let y=0;y<H;y++)for(let z=0;z<D;z++)for(let x=0;x<W;x++){const id=world[idx(x,y,z)];if(id&&B[id].tnt)list.push([x,y,z,Math.hypot(x-P.x,y-P.y,z-P.z)])}
  if(!list.length){tip('No TNT blocks in the world. Place some first.');return}
  list.sort((a,b)=>a[3]-b[3]);const n=Math.min(list.length,MAXLIT-lit.length);chainAct();
  for(let i=0;i<n;i++){const [x,y,z,d]=list[i],id=world[idx(x,y,z)];setBlock(x,y,z,0);spawnLit(x+.5,y+.5,z+.5,id,2+d*.02+Math.random()*.6,0,0,0,cur)}
  lastBoomT=now()+3;cur=null;tip(`Detonating ${n.toLocaleString()} TNT`);sfx.fuse()}
function screenshot(){renderFrame();try{const a=document.createElement('a');a.download='build-'+new Date().toISOString().slice(0,19).replace(/[:T]/g,'-')+'.png';
  a.href=renderer.domElement.toDataURL('image/png');a.click();tip('Screenshot saved')}catch(e){tip('Screenshot failed')}}

/* ============================ multiplayer ============================ */
// Rooms live in Firebase (js/backend.js). Add ?net=local to the URL to test with
// several tabs of one browser instead (no server needed).
const CODE_CH='ABCDEFGHJKMNPQRSTUVWXYZ23456789';
const genCode=()=>Array.from({length:5},()=>CODE_CH[(Math.random()*CODE_CH.length)|0]).join('');
const cleanCode=s=>String(s||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,6);
const pxUser=()=>(window.PixlectAuth&&window.PixlectAuth.user)||null;
const myName=()=>{const u=pxUser();return str(u&&u.username,24)||S.name};
const LOCALNET=new URLSearchParams(location.search).get('net')==='local';
const MP_OFF='Multiplayer can’t connect right now. If you run this site, turn on Anonymous sign-in in Firebase (see README).';
let netP=null;
function getNet(){if(netP)return netP;
  if(LOCALNET)return netP=Promise.resolve(localNet());
  netP=new Promise(res=>{const go=()=>{const b=window.BuildBackend;b.ready.then(uid=>res(uid&&b.mp?b.mp:null),()=>res(null))};
    if(window.BuildBackend)go();else{addEventListener('buildbackend',go,{once:true});setTimeout(()=>res(null),15000)}});
  netP.then(n=>{if(!n)netP=null});return netP}
function localNet(){const uid='L'+Math.random().toString(36).slice(2,10),bc=new BroadcastChannel('build-localnet'),subs=new Set();let seq=0;
  const rd=k=>{try{return JSON.parse(localStorage.getItem('bn:'+k)||'null')}catch(e){return null}};
  const fire=k=>{for(const s of subs)if(s.k===k)s.f()};
  const wr=(k,v)=>{localStorage.setItem('bn:'+k,JSON.stringify(v));bc.postMessage(k);fire(k)};
  bc.onmessage=e=>fire(e.data);
  const watch=(k,f)=>{const s={k,f};subs.add(s);setTimeout(f,0);return()=>subs.delete(s)};
  const nid=()=>Date.now().toString(36)+(seq++).toString(36)+uid;
  return {uid,
    watchRooms:(cb)=>watch('rooms',()=>cb(Object.entries(rd('rooms')||{}))),
    getRoom:async c=>(rd('rooms')||{})[c]||null,
    createRoom:async(c,d)=>{const r=rd('rooms')||{};if(r[c])throw {code:'already-exists'};r[c]={...d,at:Date.now()};wr('rooms',r)},
    updateRoom:async(c,p)=>{const r=rd('rooms')||{};if(!r[c])return;Object.assign(r[c],p,{at:Date.now()});wr('rooms',r)},
    watchRoom:(c,cb)=>watch('rooms',()=>cb((rd('rooms')||{})[c]||null)),
    watchPlayers:(c,cb)=>watch('p:'+c,()=>cb(Object.entries(rd('p:'+c)||{}))),
    setPlayer:async(c,d)=>{const p=rd('p:'+c)||{};p[uid]=d;wr('p:'+c,p)},
    removePlayer:async c=>{const p=rd('p:'+c)||{};delete p[uid];wr('p:'+c,p);const s=rd('s:'+c)||{};if(s[uid]){delete s[uid];wr('s:'+c,s)}},
    watchSkins:(c,cb)=>watch('s:'+c,()=>cb(Object.entries(rd('s:'+c)||{}))),
    setSkin:async(c,img)=>{const s=rd('s:'+c)||{};if(img)s[uid]={img};else delete s[uid];wr('s:'+c,s)},
    watchOps:(c,e,cb)=>watch('o:'+c,()=>cb((rd('o:'+c)||[]).filter(o=>o.e===e))),
    addOp:async(c,d)=>{const a=rd('o:'+c)||[];a.push({...d,id:nid(),at:Date.now()});wr('o:'+c,a)},
    watchChat:(c,cb)=>watch('c:'+c,()=>cb((rd('c:'+c)||[]).slice(-40))),
    addChat:async(c,d)=>{const a=rd('c:'+c)||[];a.push({...d,id:nid(),at:Date.now()});wr('c:'+c,a.slice(-80))}}}
function netErr(e,what){const c=e&&e.code;
  return c==='permission-denied'?`The server refused that (${what}). Check that the Firestore rules in firestore.rules are published.`:
    c==='resource-exhausted'?'The server has hit its usage limit. Try again later.':`Could not ${what} just now. Try again.`}
// sync failures (position shares, watches) would otherwise be silent — surface them, throttled
function syncWarn(e,what){if(!room)return;if(room.syncWarned&&now()-room.syncWarned<30)return;room.syncWarned=now();
  const c=e&&e.code||'';
  tip(c.indexOf('auth/')===0?'Multiplayer can’t sync: turn on Anonymous sign-in in the Firebase console (Authentication → Sign-in method), then reload the page.':
    c==='permission-denied'?`Multiplayer can’t sync (${what}): the server refused it. Publish the rules in firestore.rules.`:
    c==='resource-exhausted'?'The server has hit its usage limit; other players may not see you for a moment.':
    `Multiplayer can’t sync (${what}) — check your connection.`);console.warn('[build] sync failed:',e)}
const mpNote=s=>{$('#mpNote').textContent=s};
let roomsUnsub=null,roomRows=[];
async function renderMP(){renderServers();const u=pxUser(),nm=$('#mpName');nm.value=myName();nm.disabled=!!u;
  $('#mpNameNote').textContent=u?'Signed in with PIXLECT: other players see your username.':'Other players see this name. Sign in with PIXLECT from the contest page to use your username.';
  if(!$('#rName').value)$('#rName').placeholder=myName()+'’s room';
  const q=cleanCode(new URLSearchParams(location.search).get('room'));if(q&&!$('#jCode').value)$('#jCode').value=q;
  drawRooms();if(roomsUnsub)return;
  mpNote('Connecting…');const n=await getNet();if(!n){mpNote(MP_OFF);return}if(roomsUnsub)return;
  mpNote(LOCALNET?'Test mode: rooms are shared between tabs of this browser only.':'');
  roomsUnsub=n.watchRooms(rows=>{roomRows=rows;drawRooms()},()=>mpNote('The room list could not load.'))}
function drawRooms(){const box=$('#roomList');box.textContent='';const t=Date.now();
  const list=roomRows.filter(([c,d])=>d&&d.pub&&t-(+d.at||0)<15*60e3).sort((a,b)=>(+b[1].at||0)-(+a[1].at||0)).slice(0,20);
  if(!list.length){box.append(el('p','note','No public rooms right now. Create one and invite friends with its code.'));return}
  for(const [code,d] of list){const r=el('div','room');const m=el('div','meta');
    m.append(el('b',null,str(d.name,40)||'Room'),el('span','note',`${d.world==='flat'?'Flat':'Island'} world · host ${str(d.hostName,24)||'someone'} · code ${cleanCode(code)}`));
    const b=el('button','sbtn','Join');b.onclick=()=>joinRoom(code);r.append(m,b);box.append(r)}}

/* ---------- servers: always-on worlds anyone can join, no code needed ---------- */
const SERVERS=[{code:'PARK',name:'Build Park',desc:'Official creative free-for-all. Everyone builds in one big island world.'},
  {code:'TOWER',name:'Tower Blast',desc:'Stack it high, then blast it to pixels with friends.'},
  {code:'ARENA',name:'Build Arena',desc:'Limited (PvP): friendly build-offs and TNT fights.'}];
async function joinServer(s){mpNote('Joining '+s.name+'…');const n=await getNet();if(!n){mpNote(MP_OFF);return}
  let d=null;try{d=await n.getRoom(s.code)}catch(e){mpNote(netErr(e,'join '+s.name));return}
  if(!d){try{await n.createRoom(s.code,{name:s.name,host:n.uid,hostName:s.name,pub:true,world:'island',epoch:1,lock:false,size:W})}catch(e){}
    try{d=await n.getRoom(s.code)}catch(e){d=null}
    if(!d){mpNote('Could not reach '+s.name+' right now. Try again.');return}}
  joinRoom(s.code)}
function renderServers(){const box=$('#serverList');if(!box)return;box.textContent='';
  for(const s of SERVERS){const r=el('div','room'),m=el('div','meta');m.append(el('b',null,s.name),el('span','note',s.desc));
    const b=el('button','sbtn','Join');b.onclick=()=>joinServer(s);r.append(m,b);box.append(r)}}
$('#mpName').onchange=e=>{const v=e.target.value.trim().slice(0,24);if(v){S.name=v;saveS();if(selfAv){disposeAvatar(selfAv);selfAv=null}}};
$('#jBtn').onclick=()=>joinRoom($('#jCode').value);
$('#jCode').addEventListener('keydown',e=>{if(e.code==='Enter'){e.stopPropagation();joinRoom($('#jCode').value)}});
$('#rCreate').onclick=async()=>{const btn=$('#rCreate');btn.disabled=true;mpNote('Creating the room…');
  try{const n=await getNet();if(!n){mpNote(MP_OFF);return}
    const name=$('#rName').value.trim().slice(0,40)||myName()+'’s room';
    for(let k=0;k<6;k++){const code=genCode();if(await n.getRoom(code))continue;
      await n.createRoom(code,{name,host:n.uid,hostName:myName(),pub:$('#rPub').checked,world:$('#rWorld').value==='flat'?'flat':'island',epoch:1,lock:false,size:W});
      await joinRoom(code);return}
    mpNote('Could not find a free room code. Try again.')}catch(e){mpNote(netErr(e,'create a room'))}finally{btn.disabled=false}};
async function joinRoom(code){code=cleanCode(code);if(code.length<4){mpNote('Enter the room code your friend gave you.');return}
  mpNote('Joining '+code+'…');const n=await getNet();if(!n){mpNote(MP_OFF);return}
  let d=null;try{d=await n.getRoom(code)}catch(e){mpNote(netErr(e,'join the room'));return}
  if(!d){mpNote('There is no room with the code '+code+'.');return}
  const rs=SIZES.includes(d.size)?d.size:128;if(rs!==W){saveSP();mpNote('Loading a '+rs+' × '+rs+' world for this room…');location.href=location.pathname+'?room='+code+'&size='+rs+(LOCALNET?'&net=local':'');return}
  saveSP();leaveRoom(true);leaveVisit();clearEntities();
  room={code,d:null,net:n,uid:n.uid,sid:Math.random().toString(36).slice(2),seen:new Set(),chatSeen:new Set(),epoch:null,opsInit:false,chatInit:false,
    unsub:[],opsUnsub:null,host:false,lastSend:0,lastBeat:0,sent:'',hostBeat:now(),flushT:0};
  inGame=true;onRoomDoc(d);
  room.unsub.push(n.watchRoom(code,onRoomDoc,e=>syncWarn(e,'sync the room')),n.watchPlayers(code,onPlayers,e=>syncWarn(e,'see other players')),n.watchChat(code,onChat,()=>{}));
  if(n.watchSkins){room.unsub.push(n.watchSkins(code,onSkins,e=>syncWarn(e,'share skins')));if(skiURL)n.setSkin(code,skiURL).catch(e=>tip(netErr(e,'share your skin')))}
  try{history.replaceState(null,'','?room='+code+(W!==128?'&size='+W:'')+(LOCALNET?'&net=local':''))}catch(e){}
  mpNote('');$('#chatlog').textContent='';chatLine(null,`Joined “${str(d.name,40)||'room'}”. Code ${code}. Press Enter to chat, hold Tab to see who is here.`);resume()}
function onRoomDoc(d){if(!room)return;
  if(!d){leaveRoom(true);inGame=false;generate();dirtyAll();show('title');tip('That room no longer exists');return}
  room.d=d;room.host=d.host===room.uid;const ep=Number.isInteger(d.epoch)?d.epoch:1;
  if(ep!==room.epoch){const first=room.epoch===null;room.epoch=ep;if(room.opsUnsub)room.opsUnsub();room.seen.clear();room.opsInit=false;clearEntities();
    setSeed(0);if(d.world==='flat')flatWorld();else generate();dirtyAll();undo=[];lastBoomAct=null;outSets.clear();outFx=[];
    spawnAt(C+.5+(Math.random()-.5)*6,C+6.5+(Math.random()-.5)*6);
    if(!first)tip('The host reset the world');if(room.host){naturalMobs(6);spawnVillagers()}
    room.opsUnsub=room.net.watchOps(room.code,ep,applyOps,()=>tip('Lost the connection to the room'))}
  if(screen==='pause')renderPause()}
function applyOps(list){if(!room)return;const silent=!room.opsInit;room.opsInit=true;
  const fresh=list.filter(o=>o&&typeof o.id==='string'&&!room.seen.has(o.id)).sort((a,b)=>(+a.at||0)-(+b.at||0)||(+a.q||0)-(+b.q||0));
  for(const o of fresh){room.seen.add(o.id);if(o.sid===room.sid||o.e!==room.epoch)continue;try{applyOp(o,silent)}catch(e){console.warn('[build] bad op',e)}}
  if(silent){let n=0;while(collides(P.x,P.y,P.z)&&n++<64)P.y+=1}}
function applyOp(o,silent){
  const fx=typeof o.fx==='string'&&o.fx&&!silent?o.fx.split('|').slice(0,300).map(s=>s.split(',').map(Number)):[];
  const removed=[];
  if(typeof o.b==='string'&&o.b)for(const tok of o.b.split(',')){const k=tok.indexOf('.');if(k<1)continue;
    const i=parseInt(tok.slice(0,k),36),v=parseInt(tok.slice(k+1),36);if(!(i>=0&&i<N)||!(v>=0)||(v&255)>=B.length||(v>>8)>=SB.length)continue;
    const old=world[i],osh=shapes[i],id=v&255;if(!silent&&old&&!id)removed.push([i%W,(i/(W*D))|0,(i/W|0)%D,old,osh,0]);
    if((old===FRAME||old===STAND)&&id!==old){const k=dkey(i%W,(i/(W*D))|0,(i/W|0)%D);if(deco.has(k)){deco.delete(k);dropDecoMesh(k)}}
    world[i]=id;shapes[i]=id?v>>8:0;markDirty(i%W,(i/W|0)%D)}
  // what item frames and armour stands hold (also replayed for players who join later)
  if(typeof o.fx==='string'&&o.fx.includes('D'))for(const t of o.fx.split('|').slice(0,300)){if(t[0]!=='D')continue;const v=t.split(',').slice(1).map(Number);
    if(!v.every(Number.isInteger)||!inb(v[0],v[1],v[2]))continue;const k=dkey(v[0],v[1],v[2]);
    if(v.length===4){if(v[3]>0&&v[3]<256)deco.set(k,v[3]);else deco.delete(k)}
    else if(v.length===7&&v.slice(3).every((a,p)=>a===0||(isArmor(a)&&((a-ARMOR0)&3)===p)))deco.set(k,v.slice(3));else continue;decoMesh(k)}
  if(silent)return;
  let n=0;while(collides(P.x,P.y,P.z)&&n++<4)P.y+=1;
  const tk=o.fx?o.fx.split('|'):[];
  const booms=[];
  tk.forEach((s,j)=>{const v=fx[j],kind=s[0];if(!v)return;
    if(kind==='X'&&v.length===5&&v.slice(1).every(Number.isFinite)&&B[v[4]]&&B[v[4]].tnt)booms.push({x:v[1],y:v[2],z:v[3],id:v[4],cells:[]});
    else if(kind==='M'&&v.length===6&&v.slice(1).every(Number.isFinite)&&Number.isInteger(v[4])&&v[4]>=0&&v[4]<MOBS.length){
      const b=buildMob(v[4],FLUFF_COLS[clamp(v[5]|0,0,7)]);b.g.position.set(v[1],v[2],v[3]);scene.add(b.g);burstParts(b,null,0);disposeModel(b);
      spawnSmoke(v[1],v[2]+.5,v[3],1.2,1.2,.6,.95);for(const [k,p] of puppets)if(Math.hypot(p.x-v[1],p.z-v[3])<1.5){disposeModel(p);puppets.delete(k);break}}
    else if(!v.slice(1).every(Number.isFinite))return;
    else if(kind==='R'&&v.length===7)spawnRocket(v[1],v[2],v[3],clamp(v[4],-60,60),clamp(v[5],-60,60),clamp(v[6],-60,60),true);
    else if(kind==='F'&&v.length===5&&Number.isInteger(v[4])&&v[4]>0&&fireworks.length<40)launchFirework(v[1],v[2],v[3],v[4],true);
    else if(kind==='H'&&v.length===4&&holes.length<6)spawnHole(v[1],v[2],v[3],true);
    else if(kind==='C'&&v.length===5){const b=carModel(clamp(v[4]|0,0,7));b.g.position.set(v[1],v[2],v[3]);scene.add(b.g);burstParts(b,null,3);disposeModel(b);
      fireball(v[1],v[2]+.8,v[3],2.2);for(const [k,p] of carPuppets)if(Math.hypot(p.x-v[1],p.z-v[3])<2.5){disposeModel(p);carPuppets.delete(k);break}}
    else if(kind==='L'&&v.length===9&&v.slice(1).every(Number.isFinite)&&B[v[4]]&&B[v[4]].tnt)spawnLit(v[1],v[2],v[3],v[4],clamp(v[5],0,10),v[6],v[7],v[8],null,8,true)});
  if(booms.length){for(const c of removed){let best=booms[0],bd=1e9;for(const b of booms){const d=Math.hypot(c[0]+.5-b.x,c[1]+.5-b.y,c[2]+.5-b.z);if(d<bd){bd=d;best=b}}c[5]=bd;best.cells.push(c)}
    for(const b of booms){for(let k=lit.length-1;k>=0;k--){const e=lit[k];if(e.remote&&Math.hypot(e.x-b.x,e.y-b.y,e.z-b.z)<2.5){removeLit(k);break}}
      debris(b.cells,b.x,b.y,b.z,B[b.id].tnt.r,null,true);blastFx(b.x,b.y,b.z,b.id)}}
  else if(removed.length&&removed.length<=125&&Math.hypot(removed[0][0]-P.x,removed[0][2]-P.z)<48){
    for(const [x,y,z,id,sh] of removed){if(S.pixels)shatter(x,y,z,id,sh,null,0,Math.floor(pixBudget()*.3/removed.length));else chipsOf(x+.5,y+.5,z+.5,id,4,3.5,2)}sfx.brk()}}
function flushNet(){if(!room||room.epoch===null)return;if(!outSets.size&&!outFx.length)return;
  const ent=[...outSets],fx=outFx.join('|').slice(0,20000);outSets.clear();outFx=[];
  for(let k=0;k===0||k<ent.length;k+=12000){const b=ent.slice(k,k+12000).map(([i,v])=>i.toString(36)+'.'+v.toString(36)).join(',');
    room.net.addOp(room.code,{e:room.epoch,by:room.uid,sid:room.sid,b,fx:k===0?fx:'',q:Date.now()*100+(k/12000|0)}).catch(e=>tip(netErr(e,'sync your blocks')))}}
function sendState(t){if(!room)return;if(t-room.lastSend<.2)return;room.lastSend=t;
  const s={n:myName(),x:fx2(P.x),y:fx2(P.y),z:fx2(P.z),yw:Math.round(P.yaw*1000)/1000,pt:Math.round(P.pitch*1000)/1000,h:slots[sel],fl:!!P.fly,sw:swingCount,sk:encSkin(SK),mb:mobString(t),cr:carString(t),dr:!!driving,ar:P.armor.join('.')};
  const key=JSON.stringify(s);if(key===room.sent&&t-room.lastBeat<4)return;room.sent=key;room.lastBeat=t;room.net.setPlayer(room.code,s).catch(e=>syncWarn(e,'share your position'));
  if(room.host&&t-room.hostBeat>60){room.hostBeat=t;room.net.updateRoom(room.code,{}).catch(()=>{})}}
function onPlayers(entries){if(!room)return;const t=now(),ids=new Set();
  for(const [id,d] of entries){if(id===room.uid||!d||typeof d!=='object')continue;const x=+d.x,y=+d.y,z=+d.z;if(![x,y,z].every(Number.isFinite))continue;
    ids.add(id);let r=remotes.get(id);const name=str(d.n,24)||'Player';
    const sk=typeof d.sk==='string'&&SKIN_RE.test(d.sk)?d.sk:'';
    if(!r||r.name!==name||r.sk!==sk){if(r)disposeAvatar(r.av);const si=skinImgs.get(id);
      r={id,av:makeAvatar(name,id,decSkin(sk),scene,si&&si.canvas),name,sk,x,y,z,yaw:+d.yw||0,pitch:+d.pt||0,key:'',seen:t,vis:true,sw:d.sw};remotes.set(id,r)}
    syncPuppets(id,d.mb);syncCars(id,d.cr);r.drv=!!d.dr;
    const key=JSON.stringify([x,y,z,d.yw,d.pt,d.h,d.fl,d.sw]);if(key!==r.key){r.key=key;r.seen=t}
    r.tx=x;r.ty=y;r.tz=z;r.tyaw=+d.yw||0;r.tpitch=+d.pt||0;r.fly=!!d.fl;setAvatarHeld(r.av,Number.isInteger(d.h)?d.h:0);
    if(d.sw!==r.sw){r.av.swT=0;r.sw=d.sw}
    const ar=typeof d.ar==='string'?d.ar.split('.').map(Number):[];if(ar.length===4&&ar.every((a,p)=>a===0||(isArmor(a)&&((a-ARMOR0)&3)===p)))dressAvatar(r.av,ar)}
  for(const [id,r] of remotes)if(!ids.has(id)){disposeAvatar(r.av);remotes.delete(id);clearPuppets(id);clearCarPuppets(id)}}
function updateRemotes(dt){const t=now(),k=1-Math.pow(.0001,dt);
  for(const r of remotes.values()){r.vis=t-r.seen<20;r.av.g.visible=r.vis;if(!r.vis)continue;const ox=r.x,oz=r.z;
    if(Math.hypot(r.tx-r.x,r.ty-r.y,r.tz-r.z)>16){r.x=r.tx;r.y=r.ty;r.z=r.tz}else{r.x+=(r.tx-r.x)*k;r.y+=(r.ty-r.y)*k;r.z+=(r.tz-r.z)*k}
    let dy=r.tyaw-r.yaw;dy=((dy+Math.PI)%(2*Math.PI)+2*Math.PI)%(2*Math.PI)-Math.PI;r.yaw+=dy*k;r.pitch+=(r.tpitch-r.pitch)*k;
    r.av.g.position.set(r.x,r.y,r.z);r.av.g.rotation.y=r.yaw;animAvatar(r.av,dt,Math.hypot(r.x-ox,r.z-oz)/Math.max(dt,1e-3),r.pitch,r.fly);if(r.drv){r.av.legL.rotation.x=r.av.legR.rotation.x=-1.45}}}
function leaveRoom(){if(!room)return;flushNet();const r=room;room=null;for(const u of r.unsub)try{u()}catch(e){}if(r.opsUnsub)try{r.opsUnsub()}catch(e){}
  r.net.removePlayer(r.code).catch(()=>{});for(const x of remotes.values())disposeAvatar(x.av);remotes.clear();clearPuppets();clearCarPuppets();skinImgs.clear();outSets.clear();outFx=[];closeChat(true);
  $('#chatlog').textContent='';try{history.replaceState(null,'',location.pathname+(LOCALNET?'?net=local':''))}catch(e){}}
function renderPlayerList(box){box.textContent='';const add=(n,me,host)=>{const d=el('div','pl');d.append(el('span',null,n+(me?' (you)':'')));if(host)d.append(el('small',null,'host'));box.append(d)};
  if(!room){box.append(el('p','note','Not in a room.'));return}add(myName(),true,room.host);
  for(const r of remotes.values())if(r.vis)add(r.name,false,room.d&&r.id===room.d.host)}
$('#copyInvite').onclick=async()=>{if(!room)return;const u=location.origin+location.pathname+'?room='+room.code+(LOCALNET?'&net=local':'');
  try{await navigator.clipboard.writeText(u);tip('Invite link copied')}catch(e){tip('Copy failed. The room code is '+room.code)}};
$('#lockBtn').onclick=()=>{if(room&&room.host)room.net.updateRoom(room.code,{lock:!room.d.lock}).catch(e=>tip(netErr(e,'change the room')))};
$('#pubBtn').onclick=()=>{if(room&&room.host)room.net.updateRoom(room.code,{pub:!room.d.pub}).catch(e=>tip(netErr(e,'change the room')))};
$('#resetBtn').onclick=e=>{const b=e.currentTarget;if(!room||!room.host)return;
  if(!b.dataset.sure){b.dataset.sure=1;b.textContent='Reset for everyone?';setTimeout(()=>{b.textContent='Reset the world';delete b.dataset.sure},3000);return}
  delete b.dataset.sure;b.textContent='Reset the world';room.net.updateRoom(room.code,{epoch:room.epoch+1}).catch(e=>tip(netErr(e,'reset the world')))};

/* chat */
function openChat(pre){mode='chat';for(const k in keys)keys[k]=false;const c=$('#chatIn');c.classList.remove('hide');$('#chatlog').classList.add('open');
  c.value=pre||'';c.placeholder=room?'Say something, or type a /command':'Type a command, like /help';
  if(locked)document.exitPointerLock();setTimeout(()=>c.focus(),0)}
function closeChat(quiet){const c=$('#chatIn');if(c.classList.contains('hide'))return;c.classList.add('hide');c.blur();$('#chatlog').classList.remove('open');
  if(!quiet&&mode==='chat'){mode='play';requestLock()}}
function sendChat(t){t=String(t||'').trim().slice(0,200);if(!t)return;if(t[0]==='/'){chatLine(null,t);runCommand(t);return}
  if(!room){chatLine(null,'Chat works in multiplayer rooms. Commands start with / (try /help)');return}room.net.addChat(room.code,{by:room.uid,n:myName(),text:t}).catch(e=>chatLine(null,netErr(e,'send that')))}
function chatLine(name,text){const log=$('#chatlog'),d=el('div','cl');if(name){d.append(el('b',null,name+': '))}else d.classList.add('sys');d.append(text);log.append(d);
  while(log.children.length>40)log.firstChild.remove();setTimeout(()=>d.classList.add('old'),10000)}
function onChat(list){if(!room)return;const first=!room.chatInit;room.chatInit=true;
  const fresh=list.filter(m=>m&&typeof m.id==='string'&&!room.chatSeen.has(m.id)).sort((a,b)=>(+a.at||0)-(+b.at||0));
  fresh.forEach((m,i)=>{room.chatSeen.add(m.id);if(first&&i<fresh.length-5)return;if(typeof m.text!=='string')return;chatLine(str(m.n,24)||'Player',m.text.slice(0,200));if(!first&&m.by!==room.uid)sfx.chat()})}

/* ============================ build contest (Firebase storage, PIXLECT sign-in) ============================ */
let be=null,myId=null,isOwner=false,builds=new Map(),voteDocs=new Map(),myPicks=[],theme='',contestOn=null,busy=false;
const MAXV=3,RW=40;
const cnote=s=>{$('#cnote').textContent=s};
const okThumb=v=>typeof v==='string'&&v.length<400000&&/^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$/.test(v);
const atMs=v=>v&&typeof v.toMillis==='function'?v.toMillis():(+v||0);
const nameOf=id=>str((builds.get(id)||{}).username,40)||'Someone';
function connectBackend(){if(be||!window.BuildBackend)return;be=window.BuildBackend;
  be.ready.then(async uid=>{myId=uid;if(!uid){contestOn=false;renderContest();return}
    contestOn=true;isOwner=await be.isAdmin();let loaded=false;
    const timer=setTimeout(()=>{if(!loaded)cnote('The contest can’t be reached yet. Entries will appear when it connects.')},10000);
    be.onBuilds((rows,fromCache)=>{if(!fromCache){loaded=true;clearTimeout(timer)}builds=new Map(rows);renderContest();updateVisitBanner()},
      ()=>{clearTimeout(timer);cnote('The contest entries could not load.')});
    be.onVotes(rows=>{voteDocs=new Map(rows);const mine=voteDocs.get(myId);
      myPicks=mine&&Array.isArray(mine.picks)?mine.picks.filter(x=>typeof x==='string').slice(0,MAXV):[];renderContest();updateVisitBanner()},()=>{});
    be.onTheme(t=>{theme=str(t,80);renderContest()},()=>{});
    renderContest()})}
if(window.BuildBackend)connectBackend();else addEventListener('buildbackend',connectBackend);
setTimeout(()=>{if(!be&&contestOn===null){contestOn=false;renderContest()}},15000);
if(window.PixlectAuth)window.PixlectAuth.onChange(()=>{renderContest();if(screen==='mp')renderMP();if(selfAv){disposeAvatar(selfAv);selfAv=null}});
function tally(){const c=new Map();for(const [voter,d] of voteDocs){if(!d||!Array.isArray(d.picks))continue;
  for(const id of new Set(d.picks.slice(0,MAXV)))if(typeof id==='string'&&id!==voter&&builds.has(id))c.set(id,(c.get(id)||0)+1)}return c}
function renderContest(){
  $('#ctheme').textContent=contestOn===null?'Connecting to the contest…':contestOn===false?'The contest is offline right now. You can still build and blast.':theme?'Theme: '+theme:'No theme set for this round. Build anything.';
  const signed=!!pxUser();
  $('#csign').textContent=signed?'':'Sign in with your PIXLECT account to enter the contest and vote. You can browse and visit builds without signing in.';
  $('#cowner').classList.toggle('hide',!isOwner);$('#chome').classList.toggle('hide',!visiting);
  $('#csubmit').disabled=!contestOn||!myId||!!visiting||!signed||!inGame;
  if(visiting)cnote('Go back to your own world to submit a build.');else if(!inGame&&contestOn)cnote('Start a world and stand in your build to submit it.');
  $('#cvotes').textContent=contestOn&&myId&&signed?`· you have ${MAXV-myPicks.length} of ${MAXV} votes left`:'';
  $('#cid').textContent=myId?'Contest ID for this browser: '+myId:'';$('#cidCopy').classList.toggle('hide',!myId);
  const box=$('#entries');box.textContent='';if(!contestOn)return;
  const cnt=tally(),list=[...builds.entries()].filter(([,b])=>b&&typeof b==='object')
    .sort((a,b)=>(cnt.get(b[0])||0)-(cnt.get(a[0])||0)||atMs(b[1].at)-atMs(a[1].at));
  if(!list.length){box.append(el('p','note','No entries yet. Be the first to submit a build.'));return}
  list.forEach(([id,b],i)=>{const a=el('article','entry'),img=el('img','th');img.alt='';if(okThumb(b.thumb))img.src=b.thumb;a.append(img);
    const m=el('div','meta'),v=cnt.get(id)||0;
    m.append(el('span','rank','#'+(i+1)),el('h4',null,str(b.title,60)||'Untitled build'),el('p','by note','by '+nameOf(id)),el('p','vc',v+(v===1?' vote':' votes')));a.append(m);
    const acts=el('div','acts');
    if(id===myId)acts.append(el('span','mine','Your entry'));
    else{const on=myPicks.includes(id),vb=el('button','sbtn'+(on?' on':''),on?'Voted ✓':'Vote');vb.disabled=!myId||!signed;vb.onclick=()=>toggleVote(id);acts.append(vb)}
    const vis=el('button','sbtn ghost','Visit');vis.onclick=()=>visit(id);acts.append(vis);
    if(id===myId||isOwner){const rm=el('button','sbtn ghost','Remove');rm.onclick=()=>{if(rm.dataset.sure){removeEntry(id)}else{rm.dataset.sure=1;rm.textContent='Confirm remove'}};acts.append(rm)}
    a.append(acts);box.append(a)})}
const errText=netErr;
async function toggleVote(id){if(!contestOn||!myId)return;if(!pxUser()){tip('Sign in with PIXLECT to vote');cnote('Sign in with PIXLECT to vote.');return}
  if(id===myId){tip('You can’t vote for your own build');return}if(busy)return;
  let picks=myPicks.slice();if(picks.includes(id))picks=picks.filter(x=>x!==id);else{if(picks.length>=MAXV){tip('All 3 votes used. Take one back first.');cnote('You have used all 3 votes. Take one back first.');return}picks.push(id)}
  busy=true;try{await be.setPicks(picks);myPicks=picks;tip(picks.includes(id)?'Vote cast':'Vote taken back');sfx.click()}catch(e){cnote(errText(e,'vote'));tip(errText(e,'vote'))}
  busy=false;renderContest();updateVisitBanner()}
function encodeRegion(x0,z0){const out=[];let prev=-1,n=0,count=0;
  for(let y=BASE+1;y<BASE+64;y++)for(let z=z0;z<z0+RW;z++)for(let x=x0;x<x0+RW;x++){const i=idx(x,y,z),v=vOf(i);if(v)count++;
    if(v===prev)n++;else{if(n)out.push(prev.toString(36)+'.'+n.toString(36));prev=v;n=1}}
  out.push(prev.toString(36)+'.'+n.toString(36));return {rle:out.join(','),count}}
function decodeRegion(d){if(!d||typeof d.rle!=='string'||d.w!==RW||d.d!==RW||d.h!==63)return null;const total=RW*RW*63,a=new Uint16Array(total);let p=0;
  for(const tok of d.rle.split(',')){const [s,c]=tok.split('.'),v=parseInt(s,36),n=parseInt(c,36);
    if(!(v>=0)||(v&255)>=B.length||(v>>8)>6||!(n>0)||p+n>total)return null;a.fill(v,p,p+n);p+=n}return p===total?a:null}
function thumbShot(){outline.visible=ghost.visible=false;const hv=hand.visible;hand.visible=false;renderFrame();hand.visible=hv;
  const c=document.createElement('canvas');c.width=320;c.height=180;const g=c.getContext('2d'),s=renderer.domElement;
  let sw=s.width,sh=sw*9/16;if(sh>s.height){sh=s.height;sw=sh*16/9}g.drawImage(s,(s.width-sw)/2,(s.height-sh)/2,sw,sh,0,0,320,180);return c.toDataURL('image/jpeg',.72)}
$('#csubmit').addEventListener('click',async()=>{const u=pxUser();if(!contestOn||!myId||visiting||busy||!u||!inGame)return;
  const title=$('#ctitle').value.trim().slice(0,60)||'Untitled build';
  const x0=clamp(Math.floor(P.x)-RW/2,0,W-RW),z0=clamp(Math.floor(P.z)-RW/2,0,D-RW);
  const {rle,count}=encodeRegion(x0,z0),thumb=thumbShot();
  busy=true;$('#csubmit').disabled=true;cnote('Submitting…');
  try{await be.submit({title,thumb,count,rle,username:u.username.slice(0,40),pixlectUid:String(u.uid).slice(0,128)});
    cnote('Submitted. Other players can now visit your build and vote for it.');sfx.click()}catch(e){cnote(errText(e,'submit a build'))}
  busy=false;renderContest()});
$('#themeSave').addEventListener('click',async()=>{if(!isOwner)return;try{await be.setTheme($('#themeIn').value.trim().slice(0,80));cnote('Theme saved.')}catch(e){cnote(errText(e,'save the theme'))}});
$('#cidCopy').addEventListener('click',async()=>{if(!myId)return;try{await navigator.clipboard.writeText(myId);cnote('Contest ID copied.')}catch(e){cnote('Copy failed. Select the ID and copy it by hand.')}});
async function removeEntry(id){try{await be.remove(id);cnote('Entry removed.')}catch(e){cnote(errText(e,'remove the entry'))}}
async function visit(id){if(busy||!be)return;if(room){cnote('Leave the multiplayer room before visiting builds.');return}
  busy=true;cnote('Loading the build…');let data=null;
  try{data=decodeRegion(await be.loadData(id))}catch(e){}
  busy=false;if(!data){cnote('This build could not be loaded.');return}
  if(!visiting){saveSP();home={world:world.slice(),shapes:shapes.slice(),P:{...P},undo,blasted,lastBoomAct,inGame,inf,OX,OZ,deco:[...deco]}}
  clearEntities();flatWorld();const x0=C-20,z0=C-20;let p=0;
  for(let y=BASE+1;y<BASE+64;y++)for(let z=z0;z<z0+RW;z++)for(let x=x0;x<x0+RW;x++){const v=data[p++],i=idx(x,y,z);world[i]=v&255;shapes[i]=(v&255)?v>>8:0}
  dirtyAll();undo=[];lastBoomAct=null;spawnAt(C+.5,z0-5.5);P.yaw=Math.PI;P.pitch=-.2;
  visiting={id,title:str((builds.get(id)||{}).title,60)||'Untitled build'};cnote('');inGame=true;resume();updateVisitBanner();
  tip('Visiting. Blast away: it only changes your copy.')}
function goHome(){if(!visiting||!home)return;const h=home;clearEntities();visiting=null;home=null;updateVisitBanner();
  if(!h.inGame){inGame=false;generate();dirtyAll();show('title');return}
  world.set(h.world);shapes.set(h.shapes);inf=h.inf;OX=h.OX;OZ=h.OZ;deco.clear();for(const [k,v] of h.deco)deco.set(k,v);Object.assign(P,h.P);undo=h.undo;blasted=h.blasted;lastBoomAct=h.lastBoomAct;dirtyAll();renderContest();tip('Back in your world')}
function leaveVisit(){if(!visiting)return;visiting=null;home=null;updateVisitBanner()}
$('#goHomeBtn').addEventListener('click',()=>{const g=home&&home.inGame;goHome();if(g)resume()});
function updateVisitBanner(){const v=$('#visit');if(!visiting){v.classList.add('hide');return}v.classList.remove('hide');v.textContent='';
  const voted=myPicks.includes(visiting.id),own=visiting.id===myId;
  v.append(`Visiting “${visiting.title}” by ${nameOf(visiting.id)} · `);
  if(!own){v.append(el('kbd',null,'V'),voted?' voted ✓ (press again to take back) · ':' vote · ')}
  v.append(el('kbd',null,'H'),' back to your world')}

/* ============================ ray tracing mode ============================ */
// The scene is drawn into a texture. A shader then traces rays through a 3D copy of the block grid,
// at half resolution: one ray toward the sun (or moon) for real shadows, and short rays around each
// surface for ambient occlusion and the glow of lamps, magma and ember crystals. A last pass lights
// the full-resolution picture with the result.
const RT=(()=>{
  // ray tracing needs a real graphics card: computers that draw 3D in software (no GPU) can't run it
  let gpu='';try{const gl=renderer.getContext(),x=gl.getExtension('WEBGL_debug_renderer_info');gpu=x?String(gl.getParameter(x.UNMASKED_RENDERER_WEBGL)):''}catch(e){}
  const soft=/swiftshader|llvmpipe|softpipe|software|basic render|microsoft basic/i.test(gpu);
  const ok=!soft&&!!(THREE.DataTexture3D&&renderer.capabilities.isWebGL2);if(!ok){if(S.rt){S.rt=0;saveS()}return {ok:false,soft,gpu,render(){}}}
  const vox=new Uint8Array(N),OCC=new Uint8Array(256);
  for(let i=1;i<B.length;i++){const b=B[i];OCC[i]=b.pass?0:b.glow?204:b.glass?90:b.soft?140:255}
  const vtex=new THREE.DataTexture3D(vox,W,D,H);vtex.format=THREE.RedFormat;vtex.type=THREE.UnsignedByteType;
  vtex.minFilter=vtex.magFilter=THREE.NearestFilter;vtex.unpackAlignment=1;vtex.needsUpdate=true;
  const size=new THREE.Vector2();renderer.getDrawingBufferSize(size);
  const target=new THREE.WebGLRenderTarget(size.x,size.y,{depthTexture:new THREE.DepthTexture(size.x,size.y)});
  const lightT=new THREE.WebGLRenderTarget(size.x>>1,size.y>>1,{minFilter:THREE.LinearFilter,magFilter:THREE.LinearFilter,depthBuffer:false});
  const vs='varying vec2 vUv;void main(){vUv=uv;gl_Position=vec4(position.xy,0.,1.);}';
  const lightMat=new THREE.ShaderMaterial({depthTest:false,depthWrite:false,vertexShader:vs,
    uniforms:{tDepth:{value:target.depthTexture},vox:{value:vtex},uSize:{value:new THREE.Vector3(W,D,H)},px:{value:new THREE.Vector2()},
      projInv:{value:new THREE.Matrix4()},viewInv:{value:new THREE.Matrix4()},camPos:{value:new THREE.Vector3()},sunDir:{value:sunDir},
      sunPow:{value:1},amb:{value:1},steps:{value:48},aoRays:{value:4},aoSteps:{value:5}},
    fragmentShader:`precision highp float;precision highp sampler3D;
uniform sampler2D tDepth;uniform sampler3D vox;uniform vec3 uSize,camPos,sunDir;uniform vec2 px;uniform mat4 projInv,viewInv;
uniform float sunPow,amb;uniform int steps,aoRays,aoSteps;varying vec2 vUv;
vec3 posAt(vec2 uv){float d=texture2D(tDepth,uv).x;vec4 v=projInv*vec4(uv*2.-1.,d*2.-1.,1.);v/=v.w;return (viewInv*v).xyz;}
// walk the grid cell by cell (DDA); returns how much light gets through, adds glow met on the way
float trace(vec3 ro,vec3 rd,int maxS,float maxT,inout float glow){
  vec3 cell=floor(ro),st=sign(rd),inv=1./max(abs(rd),vec3(1e-5));vec3 tMax=(st*(cell-ro)+st*.5+.5)*inv;float T=1.,t=0.;
  for(int i=0;i<100;i++){if(i>=maxS)break;
    if(tMax.x<tMax.y&&tMax.x<tMax.z){t=tMax.x;cell.x+=st.x;tMax.x+=inv.x;}else if(tMax.y<tMax.z){t=tMax.y;cell.y+=st.y;tMax.y+=inv.y;}else{t=tMax.z;cell.z+=st.z;tMax.z+=inv.z;}
    if(t>maxT||cell.y>=uSize.z||cell.x<0.||cell.z<0.||cell.x>=uSize.x||cell.z>=uSize.y)break;if(cell.y<0.){T=0.;break;}
    float v=texelFetch(vox,ivec3(cell.xzy),0).r;
    if(v>.02){if(v>.75&&v<.85){glow+=1.5/(1.+t*t*.35);T=0.;break;}T*=v>.9?0.:v>.5?.45:.62;if(T<.04){T=0.;break;}}}
  return T;}
float h12(vec2 p){return fract(sin(dot(p,vec2(12.9898,78.233)))*43758.5453);}
void main(){float d=texture2D(tDepth,vUv).x;if(d>=1.){gl_FragColor=vec4(1.,0.,0.,1.);return;}
  vec3 wp=posAt(vUv),wx=posAt(vUv+vec2(px.x,0.)),wy=posAt(vUv+vec2(0.,px.y));
  vec3 n=normalize(cross(wx-wp,wy-wp));if(dot(n,camPos-wp)<0.)n=-n;vec3 an=abs(n);
  n=an.x>an.y&&an.x>an.z?vec3(sign(n.x),0,0):an.y>an.z?vec3(0,sign(n.y),0):vec3(0,0,sign(n.z));// blocks are axis aligned
  float dist=length(camPos-wp);vec3 p=wp+n*.03;float glow=0.,g0=0.;
  float sh=1.;if(sunPow>0.&&dist<120.)sh=trace(p,normalize(sunDir),steps,80.,g0);
  vec3 t1=abs(n.y)>.5?vec3(1,0,0):vec3(0,1,0),t2=cross(n,t1);t1=cross(t2,n);float occ=0.,rot=h12(gl_FragCoord.xy)*6.2832;
  for(int i=0;i<8;i++){if(i>=aoRays)break;float a=rot+float(i)*2.39996,r=.35+.55*fract(float(i)*.618+.3);
    vec3 dir=normalize(n*(1.-r*.6)+(t1*cos(a)+t2*sin(a))*r);float g=0.;occ+=1.-trace(p,dir,aoSteps,3.2,g);glow+=g;}
  occ/=float(aoRays);glow/=float(aoRays);
  gl_FragColor=vec4(mix(1.-.52*sunPow,1.,sh)*(1.-occ*.62)*amb,(1.-sh)*sunPow*.35,min(glow,1.6)*.5,1.);}`});
  const finalMat=new THREE.ShaderMaterial({depthTest:false,depthWrite:false,vertexShader:vs,
    uniforms:{tColor:{value:target.texture},tDepth:{value:target.depthTexture},tLight:{value:lightT.texture},sky:{value:new THREE.Color()}},
    fragmentShader:`precision highp float;uniform sampler2D tColor,tDepth,tLight;uniform vec3 sky;varying vec2 vUv;
void main(){vec4 col=texture2D(tColor,vUv);if(texture2D(tDepth,vUv).x>=1.){gl_FragColor=col;return;}vec4 L=texture2D(tLight,vUv);
  vec3 c=col.rgb*L.r;c=mix(c,c*(sky*.6+.55),L.g);c+=col.rgb*vec3(1.,.6,.3)*L.b*2.2;gl_FragColor=vec4(c,col.a);}`});
  const quad=new THREE.Mesh(new THREE.PlaneGeometry(2,2),lightMat);quad.frustumCulled=false;const pscene=new THREE.Scene();pscene.add(quad);
  const pcam=new THREE.OrthographicCamera(-1,1,1,-1,0,1);let last=0;
  function upload(){for(let i=0;i<N;i++)vox[i]=OCC[world[i]];vtex.needsUpdate=true;rtDirty=false}
  function render(){const t=now();if(rtDirty&&t-last>(N>3e6?1:.25)){last=t;upload()}
    renderer.getDrawingBufferSize(size);if(target.width!==size.x||target.height!==size.y){target.setSize(size.x,size.y);lightT.setSize(size.x>>1,size.y>>1)}
    camera.updateMatrixWorld();const u=lightMat.uniforms;u.projInv.value.copy(camera.projectionMatrixInverse);u.viewInv.value.copy(camera.matrixWorld);
    u.camPos.value.copy(camera.position);u.px.value.set(1/size.x,1/size.y);
    u.sunPow.value=envMode===0?sunPow:0;u.amb.value=envMode===1?.85:1;
    const hq=S.rt>=2;u.steps.value=hq?96:48;u.aoRays.value=hq?8:4;u.aoSteps.value=hq?6:4;finalMat.uniforms.sky.value.copy(scene.background);
    renderer.setRenderTarget(target);renderer.clear();renderer.render(scene,camera);
    quad.material=lightMat;renderer.setRenderTarget(lightT);renderer.render(pscene,pcam);
    quad.material=finalMat;renderer.setRenderTarget(null);renderer.clear();renderer.render(pscene,pcam)}
  // if the GPU gives up, switch ray tracing off and reload
  renderer.domElement.addEventListener('webglcontextlost',e=>{e.preventDefault();if(!S.rt)return;S.rt=0;saveS();
    tip('Ray tracing was too heavy for this graphics card, so it is off now. Reloading…');setTimeout(()=>location.reload(),1800)});
  return {ok:true,soft:false,gpu,render}})();
const RT_OFF=()=>RT.soft?'Ray tracing needs a graphics card. This computer draws 3D without one, so it stays off.':'Ray tracing needs WebGL 2, which this browser does not have.';

/* ============================ Blueprint Tablet Mod ============================ */
// Each blueprint writes blocks with put(x,y,z,id,shape) around x=0,z=0 from y=0 up; id 0 carves air (so rooms come out hollow).
// r() is a seeded random, so the random builds change every time you press Random but stay the same while you look at them.
const BP_LIST=[
  ['Cottage','A cosy plank cottage with a log frame, glass windows, a brick roof and a lantern by the door.',(put,r)=>{const w=3,d=4,wall=[PLANKS,PLANKS,MUDBRICK,STONEBRICK][r()*4|0];
    for(let x=-w;x<=w;x++)for(let z=-d;z<=d;z++){put(x,0,z,COBBLE);for(let y=1;y<=4;y++){const edge=Math.abs(x)===w||Math.abs(z)===d,corner=Math.abs(x)===w&&Math.abs(z)===d;
      put(x,y,z,!edge?0:corner?LOG:(y===2||y===3)&&(x===0||z===0||Math.abs(z)===2)&&!(z===-d&&x===0)?GLASS:wall)}}
    put(0,1,-d,0);put(0,2,-d,0);put(1,2,-d-1,LANTERN,39);
    for(let k=0;k<=w+1;k++)for(let z=-d-1;z<=d+1;z++){const y=5+k;if(k<w+1){put(-w-1+k,y,z,BRICK);put(w+1-k,y,z,BRICK)}else put(0,y,z,BRICK,1)}
    for(let k=1;k<w;k++)for(let x=-w+k;x<=w-k;x++){put(x,5+k,-d,wall);put(x,5+k,d,wall)}
    put(2,1,2,BED,15);put(-2,1,2,TABLE,16);put(-2,1,-2,SHELF)}],
  ['Watchtower','A tall cobblestone tower with a ladder-free spiral of slabs, battlements and a beacon on top.',(put,r)=>{const h=12+(r()*4|0);
    for(let y=0;y<=h;y++)for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++){const edge=Math.abs(x)===2||Math.abs(z)===2;put(x,y,z,edge?(y%4===2&&(x===0||z===0)?GLASS:y<3?MOSSY:COBBLE):y===0?COBBLE:0)}
    const sp=[[-1,-1],[0,-1],[1,-1],[1,0],[1,1],[0,1],[-1,1],[-1,0]];for(let y=1;y<h;y++){const [x,z]=sp[y%8];put(x,y,z,STONEBRICK,1)}
    put(0,1,-2,0);put(0,2,-2,0);
    for(let x=-3;x<=3;x++)for(let z=-3;z<=3;z++){put(x,h+1,z,STONEBRICK);if((Math.abs(x)===3||Math.abs(z)===3)&&(x+z)%2===0)put(x,h+2,z,STONEBRICK)}
    put(0,h+2,0,GLOWSTONE)}],
  ['Castle','A stone castle: four corner towers, battlements, a gate and a courtyard.',(put)=>{const R=8;
    for(let x=-R;x<=R;x++)for(let z=-R;z<=R;z++){put(x,0,z,STONEBRICK);const edge=Math.abs(x)===R||Math.abs(z)===R;
      for(let y=1;y<=6;y++)put(x,y,z,edge?(y===4&&(x%3===0||z%3===0)?GLASS:STONEBRICK):0);if(edge&&(x+z)%2===0)put(x,7,z,STONEBRICK)}
    for(const [cx,cz] of [[-R,-R],[R,-R],[-R,R],[R,R]])for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++){if(Math.hypot(x,z)>2.4)continue;
      for(let y=0;y<=10;y++)put(cx+x,y,cz+z,Math.hypot(x,z)>1.4?(y>8?BRICK:STONEBRICK):y===0?STONEBRICK:0);if(Math.hypot(x,z)>1.4&&(x+z)%2===0)put(cx+x,11,cz+z,BRICK)}
    for(let y=1;y<=4;y++)for(let x=-1;x<=1;x++)put(x,y,-R,0);put(-2,3,-R-1,LANTERN,39);put(2,3,-R-1,LANTERN,39);
    for(let x=-1;x<=1;x++)for(let z=-1;z<=1;z++)put(x,1,z,x===0&&z===0?WATER:STONEBRICK)}],
  ['Pyramid','A stepped sandstone pyramid with a gold cap.',(put)=>{const R=8;
    for(let y=0;y<=R;y++){const k=R-y;for(let x=-k;x<=k;x++)for(let z=-k;z<=k;z++)put(x,y,z,y===R?GOLD:Math.abs(x)===k||Math.abs(z)===k?SANDSTONE:0)}
    for(let y=1;y<=2;y++)for(let z=-8;z<=-5;z++)put(0,y,z,0);put(0,1,0,GOLD);put(1,1,0,LANTERN,39);put(-1,1,0,LANTERN,39)}],
  ['Modern house','A white two-storey house with glass walls and a flat roof terrace.',(put,r)=>{const acc=CONCRETE[[1,2,4,5,6][r()*5|0]];
    for(let x=-5;x<=5;x++)for(let z=-4;z<=4;z++){put(x,0,z,QUARTZ);for(let y=1;y<=8;y++){const edge=Math.abs(x)===5||Math.abs(z)===4;
      put(x,y,z,y===4||y===8?QUARTZ:!edge?0:(Math.abs(x)===5&&Math.abs(z)===4)?QUARTZ:z===-4||x===5?GLASS:CONCRETE[0])}}
    for(let x=-5;x<=5;x++)for(let z=-4;z<=4;z++)if(Math.abs(x)===5||Math.abs(z)===4)put(x,9,z,GLASS);
    for(let x=-1;x<=0;x++)for(let y=1;y<=2;y++)put(x,y,-4,0);for(let z=-3;z<=3;z++)put(-5,4,z,acc);
    put(3,1,2,SOFA,27);put(3,1,1,SOFA,27);put(1,1,1,COFFEE,31);put(-3,1,3,FLAMP,32);put(-3,5,2,BED,15);put(4,9,3,PLANT,33)}],
  ['Lighthouse','A red-and-white striped lighthouse with a glowing lamp room.',(put)=>{const h=16;
    for(let y=0;y<=h;y++)for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++){const d=Math.hypot(x,z);if(d>2.3)continue;put(x,y,z,d>1.5?(((y/3)|0)%2?CONCRETE[1]:CONCRETE[0]):y===0?COBBLE:0)}
    for(let x=-3;x<=3;x++)for(let z=-3;z<=3;z++)if(Math.hypot(x,z)<3.3)put(x,h+1,z,STONEBRICK);
    for(let y=h+2;y<=h+4;y++)for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++){const d=Math.hypot(x,z);if(d>2.3)continue;put(x,y,z,d>1.5?GLASS:x===0&&z===0?LAMP:0)}
    for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++)if(Math.hypot(x,z)<2.3)put(x,h+5,z,CONCRETE[1]);put(0,h+6,0,CONCRETE[1],1);put(0,1,-2,0);put(0,2,-2,0)}],
  ['Fountain','A round stone fountain with water, flowers and lanterns.',(put)=>{
    for(let x=-5;x<=5;x++)for(let z=-5;z<=5;z++){const d=Math.hypot(x,z);if(d>5.4)continue;put(x,0,z,STONEBRICK);
      if(d>3.6&&d<=4.6)put(x,1,z,STONEBRICK,1);else if(d<=3.6)put(x,1,z,WATER);else if((x+z)%3===0)put(x,1,z,(x*z)%2?FLOWER_R:FLOWER_Y,40)}
    for(let y=1;y<=3;y++)put(0,y,0,QUARTZ);put(0,4,0,WATER);for(const [x,z] of [[5,0],[-5,0],[0,5],[0,-5]])put(x,1,z,LANTERN,39)}],
  ['Treehouse','A big oak tree with a plank house up in the branches.',(put)=>{
    for(let y=0;y<=11;y++)put(0,y,0,LOG);for(let x=-3;x<=3;x++)for(let z=-3;z<=3;z++){put(x,6,z,PLANKS);const edge=Math.abs(x)===3||Math.abs(z)===3;
      if(edge){put(x,7,z,(x+z)%2?PLANKS:GLASS);put(x,8,z,PLANKS)}else for(let y=7;y<=8;y++)if(x||z)put(x,y,z,0)}
    for(let x=-3;x<=3;x++)for(let z=-3;z<=3;z++)put(x,9,z,PLANKS,1);put(0,7,-3,0);
    for(let x=-4;x<=4;x++)for(let z=-4;z<=4;z++)for(let y=10;y<=13;y++)if(Math.hypot(x,z,(y-11.5)*1.3)<4.6&&!(x===0&&z===0&&y<12))put(x,y,z,LEAVES);
    for(let y=1;y<=5;y++)put(0,y,-1,PLANKS,1);put(1,7,1,LANTERN,39)}],
  ['Bridge','A long plank bridge with log rails and lanterns. Point it across a gap.',(put)=>{
    for(let z=-9;z<=9;z++){for(let x=-2;x<=2;x++)put(x,0,z,PLANKS);put(-2,1,z,z%3===0?LOG:PLANKS,z%3===0?0:1);put(2,1,z,z%3===0?LOG:PLANKS,z%3===0?0:1);
      if(z%6===0){put(-2,2,z,LANTERN,39);put(2,2,z,LANTERN,39)}}},true],
  ['Rocket','A rocket on its launch pad, ready for lift-off.',(put)=>{
    for(let x=-3;x<=3;x++)for(let z=-3;z<=3;z++)put(x,0,z,CONCRETE[7]);
    for(let y=1;y<=13;y++)for(let x=-1;x<=1;x++)for(let z=-1;z<=1;z++){const c=x!==0||z!==0;put(x,y,z,!c?0:y>=11?CONCRETE[1]:y===8&&(x===0||z===0)?GLASS:QUARTZ)}
    put(0,14,0,CONCRETE[1]);put(0,15,0,CONCRETE[1],1);
    for(const [x,z] of [[2,0],[-2,0],[0,2],[0,-2]])for(let y=1;y<=3;y++)put(x,y,z,CONCRETE[1]);put(0,1,0,MAGMA)}],
  ['Giant TNT','A 5 × 5 × 5 cube of TNT with a fuse on top. Light it and run.',(put)=>{
    for(let y=0;y<5;y++)for(let x=-2;x<=2;x++)for(let z=-2;z<=2;z++)put(x,y,z,TNT);put(0,5,0,MEGA)}],
  ['Igloo','A snow dome with an ice floor, a bed and a lantern.',(put)=>{
    for(let x=-4;x<=4;x++)for(let z=-4;z<=4;z++)for(let y=0;y<=4;y++){const d=Math.hypot(x,y*1.1,z);if(d<=4.4){put(x,y,z,y===0?ICE:d>3.4?SNOW:0)}}
    put(0,1,-4,0);put(0,2,-4,0);put(0,1,-5,SNOW);put(1,1,2,BED,15);put(-1,1,2,LANTERN,39)}],
  ['Pixel heart','A giant red pixel-art heart.',(put)=>{const rows=['0110110','1111111','1111111','0111110','0011100','0001000'];
    rows.forEach((row,i)=>[...row].forEach((c,x)=>{if(c==='1')put(x-3,rows.length-1-i,0,CONCRETE[1])}));
    put(-2,4,0,CONCRETE[0])}],
  ['Random house','A house with a random size, materials and roof — different every time you press Random.',(put,r)=>{
    const w=2+(r()*4|0),d=3+(r()*4|0),h=3+(r()*3|0),M=[PLANKS,COBBLE,BRICK,STONEBRICK,MUDBRICK,QUARTZ,SANDSTONE,PRISMARINE,...CONCRETE],wall=M[r()*M.length|0],
      roofM=[BRICK,PLANKS,STONEBRICK,CONCRETE[1],CONCRETE[5],CONCRETE[7],PRISMARINE][r()*7|0],frame=[LOG,BIRCH,CHERRY,STONEBRICK,QUARTZ][r()*5|0],flat=r()<.3;
    for(let x=-w;x<=w;x++)for(let z=-d;z<=d;z++){put(x,0,z,COBBLE);for(let y=1;y<=h;y++){const edge=Math.abs(x)===w||Math.abs(z)===d,corner=Math.abs(x)===w&&Math.abs(z)===d;
      put(x,y,z,!edge?0:corner?frame:y===2&&(x+z)%2===0?GLASS:wall)}}
    put(0,1,-d,0);put(0,2,-d,0);
    if(flat){for(let x=-w-1;x<=w+1;x++)for(let z=-d-1;z<=d+1;z++)put(x,h+1,z,roofM,(Math.abs(x)===w+1||Math.abs(z)===d+1)?1:0)}
    else for(let k=0;k<=w+1;k++)for(let z=-d-1;z<=d+1;z++){const y=h+1+k;if(k<w+1){put(-w-1+k,y,z,roofM);put(w+1-k,y,z,roofM)}else put(0,y,z,roofM,1);
      if(k>0&&k<w&&(z===-d||z===d))for(let x=-w+k;x<=w-k;x++)put(x,y,z,wall)}
    if(r()<.6)put(1-w,1,d-1,BED,15);if(r()<.6)put(w-1,1,d-1,TABLE,16);put(1,2,-d-1,LANTERN,39)}],
  ['Random tower','A tower with random height, width, materials and top.',(put,r)=>{
    const rad=1.6+r()*2,h=8+(r()*14|0),M=[COBBLE,STONEBRICK,BRICK,QUARTZ,SANDSTONE,PRISMARINE,OBSIDIAN,...CONCRETE],wall=M[r()*M.length|0],band=M[r()*M.length|0],ri=Math.ceil(rad),cap=[GLOWSTONE,GOLD,LAMP,CONCRETE[1]][r()*4|0];
    for(let y=0;y<=h;y++)for(let x=-ri;x<=ri;x++)for(let z=-ri;z<=ri;z++){const dd=Math.hypot(x,z);if(dd>rad+.3)continue;put(x,y,z,dd>rad-.8?(y%5===4?band:y%5===2&&(x===0||z===0)?GLASS:wall):y===0?wall:0)}
    for(let k=0;k<=ri+1;k++)for(let x=-ri;x<=ri;x++)for(let z=-ri;z<=ri;z++)if(Math.hypot(x,z)<=rad+.3-k)put(x,h+1+k,z,band);put(0,h+ri+3,0,cap);put(0,1,-ri,0);put(0,2,-ri,0)}]];
let bpIdx=0,bpSeed=1,bpRot=0,bpPick=null,bpCache=null;
// run a blueprint into a list of [x,y,z,id,shape], rotated by rot quarter turns
function bpBlocks(i,seed,rot){const out=new Map(),r=seeded(seed);BP_LIST[i][2]((x,y,z,id,sh=0)=>{for(let k=0;k<rot;k++)[x,z]=[-z,x];
    if(sh>=27&&sh<=30)for(let k=0;k<rot;k++)sh=27+[2,3,1,0][sh-27];// sofas turn with the build
    out.set(x+','+y+','+z,[x,y,z,id,sh])},r);return [...out.values()]}
function bpCurrent(){const k=bpIdx+'_'+bpSeed+'_'+bpRot;if(!bpCache||bpCache.k!==k)bpCache={k,list:bpBlocks(bpIdx,bpSeed,bpRot)};return bpCache.list}
// draw a build in 3D (isometric) on a 2D canvas, textured straight from the block atlas
function drawBlueprint(cv,list){const g=cv.getContext('2d'),Wc=cv.width,Hc=cv.height;g.setTransform(1,0,0,1,0,0);
  const grd=g.createLinearGradient(0,0,0,Hc);grd.addColorStop(0,'#bfe3ff');grd.addColorStop(1,'#eaf6ff');g.fillStyle=grd;g.fillRect(0,0,Wc,Hc);
  const solid=list.filter(b=>b[3]);if(!solid.length)return;const has=new Set(solid.map(b=>b[0]+','+b[1]+','+b[2]));
  const c30=Math.cos(Math.PI/6),s30=.5;let x0=1e9,x1=-1e9,y0=1e9,y1=-1e9;
  for(const [x,y,z] of solid)for(const [a,b,cc] of [[0,0,0],[1,0,1],[1,1,0],[0,1,1],[1,0,0],[0,0,1],[0,1,0],[1,1,1]]){const sx=(x+a-z-cc)*c30,sy=(x+a+z+cc)*s30-(y+b);
    x0=Math.min(x0,sx);x1=Math.max(x1,sx);y0=Math.min(y0,sy);y1=Math.max(y1,sy)}
  const sc=Math.min((Wc-30)/(x1-x0),(Hc-30)/(y1-y0),40),ox=Wc/2-(x0+x1)/2*sc,oy=Hc/2-(y0+y1)/2*sc;
  const Pt=(x,y,z)=>[ox+(x-z)*c30*sc,oy+((x+z)*s30-y)*sc];
  // ground shadow
  g.fillStyle='rgba(40,70,40,.18)';for(const [x,y,z] of solid)if(y===0){const p=Pt(x,0,z),q=Pt(x+1,0,z),w2=Pt(x,0,z+1),e=Pt(x+1,0,z+1);g.beginPath();g.moveTo(...p);g.lineTo(...q);g.lineTo(...e);g.lineTo(...w2);g.fill()}
  solid.sort((a,b)=>(a[0]+a[1]+a[2])-(b[0]+b[1]+b[2])||a[1]-b[1]);
  const face=(tl,o,ux,uy,vx,vy,shade,alpha)=>{const tc=tl%COLS,tr=tl/COLS|0;g.setTransform(ux/TS,uy/TS,vx/TS,vy/TS,o[0],o[1]);g.globalAlpha=alpha;
    g.drawImage(atlas,tc*TS,tr*TS,TS,TS,0,0,TS+.6,TS+.6);if(shade<1){g.fillStyle=`rgba(0,0,0,${1-shade})`;g.fillRect(0,0,TS+.6,TS+.6)}g.globalAlpha=1;g.setTransform(1,0,0,1,0,0)};
  for(const [x,y,z,id,sh] of solid){const b=B[id];if(!b)continue;const bb=SB[sh]||SB[0],full=!sh,al=b.glass?.55:1,gl=b.glow?1:0;
    const X0=x+bb[0],X1=x+bb[3],Y0=y+bb[1],Y1=y+bb[4],Z0=z+bb[2],Z1=z+bb[5];
    const ux=[(X1-X0)*c30*sc,(X1-X0)*s30*sc],vz=[-(Z1-Z0)*c30*sc,(Z1-Z0)*s30*sc],hy=(Y1-Y0)*sc;
    if(!full||!has.has(x+','+(y+1)+','+z))face(b.t[0],Pt(X0,Y1,Z0),ux[0],ux[1],vz[0],vz[1],1,al);
    if(!full||!has.has((x+1)+','+y+','+z))face(b.t[1],Pt(X1,Y1,Z0),vz[0],vz[1],0,hy,gl?1:.8,al);
    if(!full||!has.has(x+','+y+','+(z+1)))face(b.t[1],Pt(X0,Y1,Z1),ux[0],ux[1],0,hy,gl?1:.62,al)}}
function renderTablet(){const [name,desc]=BP_LIST[bpIdx],list=bpCurrent(),n=list.filter(b=>b[3]).length;
  drawBlueprint($('#tabCv'),list);$('#tabName').textContent=name;$('#tabDesc').textContent=desc;
  $('#tabMeta').textContent=`${bpIdx+1} / ${BP_LIST.length} · ${n.toLocaleString()} blocks · turned ${bpRot*90}°`;
  for(const b of $('#tabList').children)b.classList.toggle('on',+b.dataset.i===bpIdx)}
function bpStep(d){bpIdx=(bpIdx+d+BP_LIST.length)%BP_LIST.length;renderTablet();sfx.click()}
function openTablet(){const box=$('#tabList');if(!box.children.length)BP_LIST.forEach((bp,i)=>{const b=el('button','tabItem',bp[0]);b.dataset.i=i;b.onclick=()=>{bpIdx=i;renderTablet();sfx.click()};box.append(b)});
  show('tablet');renderTablet();tone('sine',660,990,.04,.12)}
$('#tabPrev').onclick=()=>bpStep(-1);$('#tabNext').onclick=()=>bpStep(1);
$('#tabRotL').onclick=()=>{bpRot=(bpRot+3)%4;renderTablet();sfx.click()};$('#tabRotR').onclick=()=>{bpRot=(bpRot+1)%4;renderTablet();sfx.click()};
$('#tabRand').onclick=()=>{const rnd=BP_LIST.map((b,i)=>i).filter(i=>BP_LIST[i][0].startsWith('Random'));
  bpIdx=Math.random()<.6?rnd[Math.random()*rnd.length|0]:Math.random()*BP_LIST.length|0;bpSeed=1+Math.floor(Math.random()*1e9);bpRot=Math.random()*4|0;renderTablet();sfx.click()};
$('#tabPlace').onclick=()=>{bpPick={i:bpIdx,seed:bpSeed,rot:bpRot,list:bpCurrent()};resume();tip(BP_LIST[bpIdx][0]+': right click where it should stand. Click (left) to open the tablet again.')};
$('#tabClose').onclick=()=>resume();
// the see-through preview of the chosen build where it will land
const BP_MAX=6000,bpGhost=new THREE.InstancedMesh(new THREE.BoxGeometry(1,1,1),new THREE.MeshBasicMaterial({color:0x7fd4ff,transparent:true,opacity:.22,depthWrite:false}),BP_MAX);
bpGhost.count=0;bpGhost.visible=false;bpGhost.frustumCulled=false;scene.add(bpGhost);let bpGhostKey=null;
function bpAnchor(h){return [h.x+h.nx,h.y+h.ny,h.z+h.nz]}
function updateBpGhost(){const on=bpPick&&inGame&&mode==='play'&&slots[sel]===TABLET&&target&&itemOn(TABLET);bpGhost.visible=!!on;if(!on)return;
  if(bpGhostKey!==bpPick){bpGhostKey=bpPick;const m=new THREE.Matrix4();let n=0;
    for(const [x,y,z,id] of bpPick.list){if(!id||n>=BP_MAX)continue;m.makeTranslation(x+.5,y+.5,z+.5);bpGhost.setMatrixAt(n++,m)}bpGhost.count=n;bpGhost.instanceMatrix.needsUpdate=true}
  const [ax,ay,az]=bpAnchor(target);bpGhost.position.set(ax,ay,az)}
function placeBlueprint(h){if(!canEdit())return;const [ax,ay,az]=bpAnchor(h),bp=BP_LIST[bpPick.i];begin();let n=0;
  const tall=new Map();
  for(const [x,y,z,id,sh] of bpPick.list){const wx=ax+x,wy=ay+y,wz=az+z;if(!inb(wx,wy,wz)||wy<1)continue;const old=get(wx,wy,wz);if(old&&B[old].unbreakable)continue;
    setBlock(wx,wy,wz,id,cur,id?sh:0);if(id){n++;if(y===0)tall.set(wx+','+wz,[wx,wy,wz,id])}}
  // foundations: fill down to the ground under the bottom layer (not for bridges)
  if(!bp[3])for(const [wx,wy,wz,id] of tall.values()){const f=B[id].glass||B[id].tnt||B[id].glow||PASS[id]?COBBLE:id;
    for(let y=wy-1,k=0;y>0&&k<16;y--,k++){const b=get(wx,y,wz);if(b&&!PASS[b]&&!B[b].soft)break;setBlock(wx,y,wz,f,cur)}}
  end();sfx.place();noise('bandpass',500,2000,.12,.4);
  for(let k=0;k<30;k++)spawnSmoke(ax+(Math.random()-.5)*10,ay+Math.random()*4,az+(Math.random()-.5)*10,1.4,1.2,.8,1);
  tip(`Built a ${bp[0].toLowerCase()} (${n.toLocaleString()} blocks). Z undoes it.`)}

/* ============================ knockback and armour ============================ */
// there are no lives: wraiths and angry guards only shove you around. Armour is for looks (on you and on armour stands).
P.armor=[0,0,0,0];const ARM_COL=['#d6d8de','#f2c43a','#5fe0dc'];
function hurtPlayer(n,why,from){if(!inGame||!from)return;P.vx+=from.x*7;P.vz+=from.z*7;P.vy=Math.max(P.vy,5.5);P.ground=false;shake=Math.min(1,shake+.1);tone('triangle',200,120,.05,.1)}
// armour shows on your avatar (third person) and on armour stands
function armorBox(par,w,h,d,col,x,y,z){const m=new THREE.Mesh(shadeGeo(new THREE.BoxGeometry(w,h,d)),new THREE.MeshBasicMaterial({color:col,vertexColors:true}));
  m.userData.own=1;m.position.set(x,y,z);par.add(m);return m}
function dressAvatar(av,a){const k=a.join();if(av.armKey===k)return;av.armKey=k;for(const m of av.armM||[]){m.parent&&m.parent.remove(m);m.geometry.dispose();m.material.dispose()}av.armM=[];
  const c=p=>ARM_COL[(a[p]-ARMOR0)>>2],add=(...q)=>av.armM.push(armorBox(...q));
  if(a[0])add(av.head,.52,.5,.52,c(0),0,.27,0);if(a[1]){add(av.g,.56,.78,.32,c(1),0,1.125,0);add(av.armL,.26,.3,.26,c(1),0,-.1,0);add(av.armR,.26,.3,.26,c(1),0,-.1,0)}
  if(a[2])for(const l of [av.legL,av.legR])add(l,.27,.5,.27,c(2),0,-.25,0);if(a[3])for(const l of [av.legL,av.legR])add(l,.28,.2,.31,c(3),0,-.66,-.01)}
function armorFigure(a){const g=new THREE.Group(),c=p=>ARM_COL[(a[p]-ARMOR0)>>2];
  if(a[0])armorBox(g,.5,.48,.5,c(0),0,1.62,0);if(a[1])armorBox(g,.54,.72,.3,c(1),0,1.1,0);
  if(a[2])for(const s of [-1,1])armorBox(g,.25,.56,.27,c(2),s*.13,.5,0);if(a[3])for(const s of [-1,1])armorBox(g,.27,.18,.3,c(3),s*.13,.15,0);return g}

/* ---------- item frames and armour stands: what they hold, keyed by position in the (endless) world ---------- */
const deco=new Map(),decoMeshes=new Map(),texCache={};
const dkey=(x,y,z)=>(x+OX)+','+y+','+(z+OZ);
function itemTex(id){if(texCache[id])return texCache[id];const t=new THREE.TextureLoader().load(icon(id));t.magFilter=t.minFilter=THREE.NearestFilter;return texCache[id]=t}
function dropDecoMesh(k){const g=decoMeshes.get(k);if(!g)return;scene.remove(g);g.traverse(o=>{if(o.isMesh&&o.userData.own){o.geometry.dispose();o.material.dispose()}});decoMeshes.delete(k)}
function decoMesh(k){dropDecoMesh(k);const v=deco.get(k);if(v==null)return;const [gx,y,gz]=k.split(',').map(Number),x=gx-OX,z=gz-OZ;if(!inb(x,y,z))return;
  const id=get(x,y,z),g=new THREE.Group();
  if(id===FRAME&&typeof v==='number'){const s=shp(x,y,z)-21;if(s<0||s>3)return;
    const m=new THREE.Mesh(new THREE.PlaneGeometry(.56,.56),new THREE.MeshBasicMaterial({map:itemTex(v),transparent:true,alphaTest:.3}));m.userData.own=1;
    const o=[[.08,.5,.5,Math.PI/2],[.92,.5,.5,-Math.PI/2],[.5,.5,.08,0],[.5,.5,.92,Math.PI]][s];m.position.set(x+o[0],y+o[1],z+o[2]);m.rotation.y=o[3];g.add(m)}
  else if(id===STAND&&Array.isArray(v)){const a=armorFigure(v);a.position.set(x+.5,y,z+.5);g.add(a)}
  else{deco.delete(k);return}
  scene.add(g);decoMeshes.set(k,g)}
function syncDeco(){for(const k of [...decoMeshes.keys()])dropDecoMesh(k);for(const k of [...deco.keys()])decoMesh(k)}
function useFrame(x,y,z,item){const k=dkey(x,y,z),cur0=deco.get(k);
  if(cur0===item||(cur0!=null&&!item)){deco.delete(k);decoMesh(k);tip('Took '+itemName(cur0)+' out of the frame')}
  else{deco.set(k,item);decoMesh(k);tip(itemName(item)+' in the frame')}if(inf)infEdited.add(ckey(x>>4,z>>4));sfx.place();
  if(room)outFx.push(['D',x,y,z,deco.get(k)||0].join(','))}
function useStand(x,y,z,item){if(get(x,y,z)===STANDTOP)y--;const k=dkey(x,y,z),a=Array.isArray(deco.get(k))?deco.get(k).slice():[0,0,0,0];
  if(isArmor(item)){a[(item-ARMOR0)&3]=item;tip(itemName(item)+' on the stand')}
  else{const mine=P.armor.slice();P.armor=a.slice();a.splice(0,4,...mine);tip(P.armor.some(Boolean)?'You took the stand’s armour':'You put your armour on the stand')}
  deco.set(k,a);decoMesh(k);if(inf)infEdited.add(ckey(x>>4,z>>4));sfx.place();
  if(room)outFx.push(['D',x,y,z,...a].join(','))}

/* ============================ commands ============================ */
// type / (or Enter, then /) to run one. Coordinates are world coordinates; ~ means where you are.
function itemByName(t){t=t.toLowerCase().replace(/[_\s]+/g,' ').trim();if(!t)return null;const n=id=>itemName(id).toLowerCase();
  return ALL.find(id=>n(id)===t)||ALL.find(id=>n(id).startsWith(t))||ALL.find(id=>n(id).includes(t))||null}
function runCommand(line){const a=line.slice(1).trim().split(/\s+/),c=(a.shift()||'').toLowerCase(),say=t=>chatLine(null,t);
  const num=(v,base)=>v==null?NaN:v[0]==='~'?base+(v.length>1?+v.slice(1):0):+v;
  switch(c){
    case 'help':case '?':say('Commands: /tp x y z · /time day|noon|night|midnight|0-24000 · /give item · /seed · /pos · '+
      '/fill x1 y1 z1 x2 y2 z2 block · /locate [structure] · /weather clear|rain|thunder · /lightning · /summon mob [count] · /kill [mobs] · /spawnpoint · /fly · /armor off · /clear. ~ means where you are.');break;
    case 'pos':say(`You are at ${Math.floor(P.x)+OX} ${Math.floor(P.y)} ${Math.floor(P.z)+OZ}`);break;
    case 'seed':say('Seed: '+(wseed||'0 (the classic world)'));break;
    case 'tp':case 'teleport':{let gx=num(a[0],P.x+OX),gy=num(a[1],P.y),gz=num(a[2],P.z+OZ);if(![gx,gy,gz].every(Number.isFinite)){say('Usage: /tp x y z');break}
      if(inf&&(Math.abs(gx)>=BORDER||Math.abs(gz)>=BORDER)){gx=clamp(gx,-BORDER+2,BORDER-2);gz=clamp(gz,-BORDER+2,BORDER-2);say('That is past the world border ('+BORDER.toLocaleString()+'), so you stop at its edge')}
      if(inf&&!room&&(gx-OX<12||gz-OZ<12||gx-OX>W-12||gz-OZ>D-12))infJump(gx,gz);const x=gx-OX,z=gz-OZ;
      if(x<1||z<1||x>W-1||z>D-1){say(`That spot is outside this world (0 to ${W})`);break}
      if(driving)exitCar();Object.assign(P,{x,y:clamp(gy,1,H+30),z,vx:0,vy:0,vz:0});let n=0;while(collides(P.x,P.y,P.z)&&n++<H)P.y+=1;
      say(`Teleported to ${Math.floor(gx)} ${Math.floor(P.y)} ${Math.floor(gz)}`);break}
    case 'time':{const v=((a[0]==='set'?a[1]:a[0])||'').toLowerCase(),named={day:.3,morning:.06,noon:.25,sunrise:.02,sunset:.48,dusk:.5,night:.7,midnight:.75};
      let t=named[v];if(t==null&&v!==''&&Number.isFinite(+v))t=+v>1?((+v%24000)/24000+.0)%1:+v;
      if(t==null){say('Usage: /time day|noon|night|midnight or a number (0-1, or 0-24000)');break}tod=t;say('Time set to '+(v||t));break}
    case 'give':case 'i':{const id=itemByName(a.filter(w=>!/^\d+$/.test(w)).join(' '));if(!id){say('No item called "'+a.join(' ')+'"');break}
      if(!itemOn(id)){say(itemName(id)+' comes from a mod that is switched off');break}slots[sel]=id;drawHotbar();say('Gave you '+itemName(id)+' (slot '+(sel+1)+')');break}
    case 'fill':{const n=[0,1,2,3,4,5].map(i=>num(a[i],[P.x+OX,P.y,P.z+OZ][i%3]));if(!n.every(Number.isFinite)){say('Usage: /fill x1 y1 z1 x2 y2 z2 block');break}
      const bn=a.slice(6).join(' '),id=/^(air|0)$/i.test(bn)?0:itemByName(bn);if(id==null||(id&&!isBlock(id))){say('No block called "'+bn+'"');break}
      const [x1,x2]=[n[0],n[3]].map(Math.floor).sort((p,q)=>p-q),[y1,y2]=[n[1],n[4]].map(Math.floor).sort((p,q)=>p-q),[z1,z2]=[n[2],n[5]].map(Math.floor).sort((p,q)=>p-q);
      const vol=(x2-x1+1)*(y2-y1+1)*(z2-z1+1);if(vol>65536){say('That is '+vol.toLocaleString()+' blocks; /fill does 65,536 at most');break}if(!canEdit())break;
      begin();let k=0;for(let y=y1;y<=y2;y++)for(let z=z1;z<=z2;z++)for(let x=x1;x<=x2;x++){const lx=x-OX,lz=z-OZ;if(!inb(lx,y,lz)||(get(lx,y,lz)&&B[get(lx,y,lz)].unbreakable))continue;setBlock(lx,y,lz,id);k++}
      end();say(`Filled ${k.toLocaleString()} blocks with ${id?B[id].name:'air'} (Z undoes it)`);break}
    case 'summon':{const v0=(a[0]||'').toLowerCase().replace(/_/g,' '),v={guard:'security villager',security:'security villager',golem:'security villager',zombie:'rift wraith'}[v0]||v0,t=MOBS.findIndex(m=>m.name.toLowerCase()===v||m.name.toLowerCase().startsWith(v)||m.name.toLowerCase().split(' ').pop()===v);
      if(!v||t<0){say('Mobs: '+MOBS.map(m=>m.name.toLowerCase()).join(', '));break}const cnt=clamp(+a[1]||1,1,10);let k=0;
      for(let i=0;i<cnt;i++){const m=spawnMob(t,P.x+LOOK.x*3+(Math.random()-.5)*2,P.y+.2,P.z+LOOK.z*3+(Math.random()-.5)*2);if(m){k++;if(t===4||t===5){m.hx=m.x;m.hz=m.z}}}
      say(`Summoned ${k} ${MOBS[t].name.toLowerCase()}${k===1?'':'s'}`);break}
    case 'kill':if(/^(mobs|all|@e)$/i.test(a[0]||'')){const k=mobs.length;clearMobs();say(`Removed ${k} mobs`)}else{respawn();say('Back at your respawn point')}break;
    case 'spawnpoint':spawnPt={x:P.x,y:P.y,z:P.z,free:true};say('Respawn point set here');break;
    case 'fly':P.fly=!P.fly;P.vy=0;say(P.fly?'Flying':'Walking');break;
    case 'armor':case 'armour':if(/^(off|none|clear)$/i.test(a[0]||'')){P.armor=[0,0,0,0];say('Armour off')}else say('Armour: '+(P.armor.filter(Boolean).map(itemName).join(', ')||'none')+' · /armor off takes it off');break;
    case 'locate':{const px=P.x+OX,pz=P.z+OZ,found=[];
      if(inf){for(const st of sitesIn(px-1024,pz-1024,px+1024,pz+1024))found.push([st.t==='extra'?st.type:st.t,st.x,st.g,st.z])}
      else{for(const v of villages)found.push(['village',v.x,v.g,v.z]);for(const c of cities)found.push(['city',c.x,c.g,c.z]);for(const e of extras)found.push([e.t,e.x,0,e.z])}
      const want=(a[0]||'').toLowerCase(),best={};for(const f of found){if(want&&!f[0].startsWith(want))continue;const d=Math.hypot(f[1]-px,f[3]-pz);if(!best[f[0]]||d<best[f[0]].d)best[f[0]]={d,f}}
      const ks=Object.keys(best);if(!ks.length){say(want?'No '+want+' nearby':'Nothing nearby');break}
      say('Nearest: '+ks.map(k=>`${k} at ${best[k].f[1]} ${best[k].f[3]} (${Math.round(best[k].d)} blocks)`).join(' · ')+' · /tp there with /tp x ~ z');break}
    case 'weather':{const v=(a[0]||'').toLowerCase(),w={clear:0,sun:0,rain:1,snow:1,thunder:2,storm:2}[v];
      if(w==null){say('Usage: /weather clear|rain|thunder. Now: '+['clear','rain','thunder'][weather]);break}if(!S.weather){S.weather=true;saveS()}setWeather(w,true);if(w)wk=Math.max(wk,.5);say('Weather: '+v);break}
    case 'lightning':case 'bolt':lightning();break;
    case 'clear':$('#chatlog').textContent='';break;
    default:say(`Unknown command /${c}. Type /help for the list.`)}}

/* ============================ main loop ============================ */
let slowN=0,carCamYaw=0,target=null,last=performance.now(),hudT=0,t0=0,demoT=2,demoN=0,saveT=30;
function updatePlayer(dt){const ctl=mode==='play';if(driving){bobAmp=0;return}
  if(ctl){if(keys.ArrowLeft)P.yaw+=2*dt;if(keys.ArrowRight)P.yaw-=2*dt;if(keys.ArrowUp)P.pitch=Math.min(1.55,P.pitch+1.5*dt);if(keys.ArrowDown)P.pitch=Math.max(-1.55,P.pitch-1.5*dt)}
  let mx=ctl?(keys.KeyD?1:0)-(keys.KeyA?1:0):0,mz=ctl?(keys.KeyS?1:0)-(keys.KeyW?1:0):0;const l=Math.hypot(mx,mz)||1;mx/=l;mz/=l;
  // Shift on foot sneaks: slow, crouched, and you will not walk off an edge
  const sneak=ctl&&!P.fly&&!!(keys.ShiftLeft||keys.ShiftRight);if(mz>=0)sprintW=false;
  const sprint=ctl&&!sneak&&(keys.ControlLeft||keys.ControlRight||sprintW)&&mz<0;P.sprint=sprint;
  crouch+=((sneak?1:0)-crouch)*Math.min(1,dt*12);
  const sp=(P.fly?13:5.4)*(sprint?1.6:1)*(sneak?.32:1),sn=Math.sin(P.yaw),cs=Math.cos(P.yaw),tx=(mx*cs+mz*sn)*sp,tz=(-mx*sn+mz*cs)*sp;
  const a=(P.ground||P.fly)?14:2.2;P.vx+=(tx-P.vx)*Math.min(1,a*dt);P.vz+=(tz-P.vz)*Math.min(1,a*dt);
  if(P.fly){const ty=ctl?((keys.Space?1:0)-(keys.ShiftLeft||keys.ShiftRight?1:0))*sp:0;P.vy+=(ty-P.vy)*Math.min(1,10*dt)}
  else if(get(Math.floor(P.x),Math.floor(P.y+.4),Math.floor(P.z))===WATER){// swimming
    P.vy=Math.max(P.vy-9*dt,-3.2);P.vx*=Math.pow(.25,dt);P.vz*=Math.pow(.25,dt);if(ctl&&keys.Space)P.vy=Math.min(P.vy+30*dt,4.2);
    if(Math.random()<dt*3)spawnChip(P.x,P.y+1.6,P.z,(Math.random()-.5)*.4,1.2,(Math.random()-.5)*.4,.8,.9,1,.6,.05,-2)}
  else{P.vy=Math.max(P.vy-28*dt,-50);if(ctl&&keys.Space&&slots[sel]===JETPACK&&modOn('jetpack'))jetpack(dt);else if(ctl&&keys.Space&&P.ground)P.vy=8.6}
  let n=0;while(collides(P.x,P.y,P.z)&&n++<64)P.y+=1;
  const fallV=P.vy,wasGround=P.ground,canStep=P.ground&&!P.fly;
  const steps=Math.ceil(Math.max(Math.abs(P.vx),Math.abs(P.vy),Math.abs(P.vz))*dt/.3)||1,h=dt/steps;P.ground=false;
  const edge=(x,z)=>sneak&&canStep&&!boxSolid(x-.3,P.y-.6,z-.3,x+.3,P.y-.01,z+.3,false);// sneaking stops you at the edge
  const stepUp=()=>{if(canStep&&!collides(P.x,P.y+.5,P.z)){P.y+=.5;stepY-=.5;return true}
    if(S.autojump&&canStep&&!collides(P.x,P.y+1.05,P.z)&&!collides(P.x,P.y+1.75,P.z)){P.vy=8.6}return false};
  for(let s=0;s<steps;s++){
    P.x+=P.vx*h;if(edge(P.x,P.z)||collides(P.x,P.y,P.z)&&!stepUp()){P.x-=P.vx*h;P.vx=0}
    P.y+=P.vy*h;if(collides(P.x,P.y,P.z)){P.y-=P.vy*h;if(P.vy<0){P.ground=true;if(P.fly&&ctl&&keys.ShiftLeft)P.fly=false}P.vy=0}
    P.z+=P.vz*h;if(edge(P.x,P.z)||collides(P.x,P.y,P.z)&&!stepUp()){P.z-=P.vz*h;P.vz=0}}
  if(P.ground&&!wasGround&&fallV<-8){landDip=Math.min(.3,(-fallV-8)*.025+.06);sfx.land();
    for(let k=0;k<8;k++)spawnSmoke(P.x+(Math.random()-.5)*1.2,P.y+.15,P.z+(Math.random()-.5)*1.2,.7,.8,.3,.9)}
  if(P.y<-30)respawn();
  riftT-=dt;if(riftT<=0&&inRift())riftJump();
  const hs=Math.hypot(P.vx,P.vz),walking=P.ground&&!P.fly&&hs>.6;
  bobAmp+=((walking&&S.bob?Math.min(1,hs/5.4):0)-bobAmp)*Math.min(1,dt*8);
  if(walking){const before=Math.floor(bobPhase/Math.PI);bobPhase+=hs*dt*1.9;if(Math.floor(bobPhase/Math.PI)!==before)footstep(hs)}
  landDip*=Math.pow(.003,dt);stepY*=Math.pow(.00002,dt);
  if(ctl&&held>=0&&locked&&held!==1&&slots[sel]!==LAUNCHER&&slots[sel]!==CAR){holdT-=dt;if(holdT<=0){act(held,true);holdT={[BLASTER]:.08,[ROCKETL]:.7,[FIREWORK]:.3}[slots[sel]]||.16}}}
// rift portals: step into one to cross between the overworld and the Underworld
let riftT=0,crouch=0,sprintW=false,lastW=0;
// footsteps sound like the block you walk on
function footstep(hs){const id=get(Math.floor(P.x),Math.floor(P.y-.2),Math.floor(P.z));if(!id||!ac)return;const v=Math.min(1,hs/5.4)*(crouch>.5?.4:1),b=B[id];
  if(id===GRASS||b.soft||id===HAY)noise('bandpass',1100+Math.random()*300,500,.05*v,.11);
  else if(id===SAND||id===GRAVEL||id===SNOW)noise('highpass',2400+Math.random()*500,1200,.045*v,.14);
  else if(id===PLANKS||id===LOG||id===BIRCH||b.door||id===TABLE||id===SHELF){tone('triangle',150+Math.random()*30,90,.05*v,.07);noise('lowpass',700,300,.03*v,.06)}
  else if(b.glass)tone('sine',1800+Math.random()*300,1500,.02*v,.05);
  else{noise('bandpass',2000+Math.random()*400,900,.05*v,.07);tone('square',110,80,.012*v,.04)}}
function inRift(){for(let y=Math.floor(P.y);y<=Math.floor(P.y+1.7);y++)for(let z=Math.floor(P.z-.35);z<=Math.floor(P.z+.35);z++)for(let x=Math.floor(P.x-.35);x<=Math.floor(P.x+.35);x++)if(get(x,y,z)===RIFT)return true;return false}
function riftJump(){riftT=2.5;const down=P.y>=BASE,x0=Math.floor(P.x),z0=Math.floor(P.z)+3;let x=x0,z=clamp(z0,1,D-2),y;
  if(down){y=BASE-3;while(y>2&&!(get(x,y-1,z)&&!PASS[get(x,y-1,z)]&&!get(x,y,z)&&!get(x,y+1,z)))y--;
    if(y<=2){y=12;for(let dz=-1;dz<=1;dz++)for(let dx=-1;dx<=1;dx++){wset(x+dx,y-1,z+dz,ASH);for(let k=0;k<3;k++)wset(x+dx,y+k,z+dz,0);markDirty(x+dx,z+dz)}}}
  else{y=H-1;while(y>BASE&&!get(x,y-1,z))y--}
  Object.assign(P,{x:x+.5,y,z:z+.5,vx:0,vy:0,vz:0,fly:false});flashV=.9;shake=Math.min(1,shake+.4);
  tone('sine',220,880,.12,.8);noise('bandpass',600,3000,.08,.9);for(let k=0;k<30;k++)spawnChip(P.x,P.y+1,P.z,(Math.random()-.5)*6,Math.random()*5,(Math.random()-.5)*6,.7,.4,1,1,.08,2);
  tip(down?'The Underworld':'Back in the overworld')}
function demo(dt){demoT-=dt;if(demoT>0)return;demoT=3.5+Math.random()*3;
  if(++demoN>16){demoN=0;clearEntities();generate();dirtyAll();undo=[];naturalMobs(12);spawnVillagers();return}
  const a=Math.random()*6.283,r=4+Math.random()*16,id=[TNT,TNT,MEGA,CLUSTER,DRILL][(Math.random()*5)|0];
  spawnLit(C+Math.cos(a)*r,H+2,C+Math.sin(a)*r,id,2.6+Math.random(),0,0,0,null,6)}
function renderFrame(){if(S.rt&&RT.ok)RT.render();else{renderer.clear();renderer.render(scene,camera)}if(inGame&&view===0&&mode!=='title'&&hand.visible){renderer.clearDepth();renderer.render(handScene,handCam)}}
let frameDt=0;
function frame(t){requestAnimationFrame(frame);const raw=(t-last)/1000,dt=Math.min(.05,raw);frameDt=dt;
  // if ray tracing makes frames take too long, switch it off
  if(S.rt&&inGame){slowN=raw>.3?slowN+1:0;if(slowN>=4){S.rt=0;saveS();slowN=0;tip('Ray tracing was too slow on this computer, so it is off now. Press Y to try again.')}}last=t;const T1=now();
  const sim=mode!=='paused'||!!room;
  if(inGame&&(mode==='play'||mode==='chat'||(mode==='paused'&&room)))updatePlayer(dt);
  infCheck();if(sim){spawnWraiths(dt);checkGuards(dt)}
  if(mode==='title')demo(dt);
  if(sim){updateFalls();updateSupport();updateFalling(dt);updateWater(dt);updateLit(dt);updateFlyers(dt);updateChips(dt);updatePix(dt);updateSmoke(dt);updateFire(dt);updateMobs(dt,t/1000);updateMods(dt);runModTicks(dt)}
  updateRemotes(dt);updatePuppets(dt,t/1000);updateCarPuppets(dt);updateHand(dt,t/1000);if(screen==='skin')drawSkinPreview(dt);
  let lazy=null;for(const ch of chunks)if(ch.dirty===true)buildChunk(ch);else if(ch.dirty)(lazy||(lazy=[])).push(ch);
  if(lazy){const pcx=P.x/CS-.5,pcz=P.z/CS-.5,t=performance.now();lazy.sort((a,b)=>Math.hypot(a.cx-pcx,a.cz-pcz)-Math.hypot(b.cx-pcx,b.cz-pcz));
    for(const ch of lazy){buildChunk(ch);if(performance.now()-t>6)break}}
  for(const c of clouds){c.position.x+=dt*1.2;if(c.position.x>W+50)c.position.x=-50}
  if(mode==='title'||!inGame){t0+=dt;const a=t0*.045;camera.position.set(C+Math.cos(a)*42,FLAT+17+Math.sin(t0*.3)*2,C+Math.sin(a)*42);camera.lookAt(C,FLAT+3,C);
    if(Math.abs(camera.fov-70)>.05){camera.fov=70;camera.updateProjectionMatrix()}target=null}
  else{const cp=Math.cos(P.pitch);LOOK.set(-Math.sin(P.yaw)*cp,Math.sin(P.pitch),-Math.cos(P.yaw)*cp);
    const bx=Math.cos(bobPhase)*.04*bobAmp;EYE.set(P.x+Math.cos(P.yaw)*bx,P.y+1.62-crouch*.28+Math.abs(Math.sin(bobPhase))*.07*bobAmp-landDip+stepY,P.z-Math.sin(P.yaw)*bx);
    if(driving){const c=driving;carCamYaw+=wrapA(c.yaw+camOff-carCamYaw)*Math.min(1,dt*4);_d.set(Math.sin(carCamYaw),.38,Math.cos(carCamYaw)).normalize();
      const o=new THREE.Vector3(c.x,c.y+1.6,c.z),hh=raycast(7,o,_d),dist=hh?Math.max(1.5,hh.t-.3):7;
      camera.position.copy(o).addScaledVector(_d,dist);camera.lookAt(c.x,c.y+1.2,c.z);camera.rotation.z=0}
    else if(view===0){camera.position.copy(EYE);camera.rotation.set(P.pitch,P.yaw,Math.cos(bobPhase)*.006*bobAmp)}
    else{const s=view===1?-1:1;_d.copy(LOOK).multiplyScalar(s);const h=raycast(4.5,EYE,_d),dist=h?Math.max(.4,h.t-.3):4.5;
      camera.position.copy(EYE).addScaledVector(_d,dist);if(view===1)camera.rotation.set(P.pitch,P.yaw,0);else camera.rotation.set(-P.pitch,P.yaw+Math.PI,0)}
    const fov=S.fov+(P.fly||P.sprint?Math.min(10,Math.hypot(P.vx,P.vz)*.6):0);if(Math.abs(camera.fov-fov)>.05){camera.fov+=(fov-camera.fov)*Math.min(1,dt*6);camera.updateProjectionMatrix()}
    target=driving?null:raycast(REACH)}
  if(inGame&&(view>0||driving)){if(!selfAv)selfAv=makeAvatar(myName(),'self',SK,scene,SKI);selfAv.g.visible=true;dressAvatar(selfAv,P.armor);selfAv.g.position.set(P.x,P.y+stepY,P.z);selfAv.g.rotation.y=P.yaw;
    setAvatarHeld(selfAv,slots[sel]);if(swingT<.05)selfAv.swT=0;animAvatar(selfAv,dt,P.ground?Math.hypot(P.vx,P.vz):0,P.pitch,P.fly);if(selfAv.tag)selfAv.tag.visible=false;
    if(driving){selfAv.legL.rotation.x=selfAv.legR.rotation.x=-1.45}}
  else if(selfAv)selfAv.g.visible=false;
  updateSky(sim?dt:0);updateWeather(sim?dt:0);
  if(target&&mode==='play'){const it=slots[sel],tool=it===LIGHTER||it===LAUNCHER,s=tool?1:brush*2+1,bb=SB[shp(target.x,target.y,target.z)];
    outline.visible=true;outline.scale.set((bb[3]-bb[0])*s+.01,(bb[4]-bb[1])*s+.01,(bb[5]-bb[2])*s+.01);
    outline.position.set(target.x+(bb[0]+bb[3])/2,target.y+(bb[1]+bb[4])/2,target.z+(bb[2]+bb[5])/2);
    if(isBlock(it)&&placeMode&&!brush){const sh=placeShape(target),b2=SB[sh];ghost.visible=true;ghost.scale.set(b2[3]-b2[0],b2[4]-b2[1],b2[5]-b2[2]);
      ghost.position.set(target.x+target.nx+(b2[0]+b2[3])/2,target.y+target.ny+(b2[1]+b2[4])/2,target.z+target.nz+(b2[2]+b2[5])/2)}else ghost.visible=false}
  else{outline.visible=false;ghost.visible=false}
  updateBpGhost();
  if(shake>.001&&inGame){camera.position.x+=(Math.random()-.5)*shake*.5;camera.position.y+=(Math.random()-.5)*shake*.5;camera.position.z+=(Math.random()-.5)*shake*.5;camera.rotation.z+=(Math.random()-.5)*shake*.03}
  shake*=Math.pow(.015,dt);flashV=Math.max(0,flashV-dt*1.8);$('#flash').style.opacity=flashV;
  if(room){if((room.flushT-=dt)<=0){room.flushT=.2;flushNet()}if(inGame)sendState(T1)}
  if(inGame&&!room&&!visiting&&(saveT-=dt)<=0){saveT=30;saveSP()}
  if(inGame&&(hudT-=dt)<=0){hudT=.25;const where=room?`Room <i>${room.code}</i> · ${1+[...remotes.values()].filter(r=>r.vis).length} online`:visiting?'Visiting':'Singleplayer';
    $('#info').innerHTML=`<b>BUILD</b>${where} · ${P.fly?'Flying':'Walking'} · ${SHAPE_NAMES[placeMode]} · Brush ${brush*2+1} · Pixels ${S.pixels?'on':'off'} · Blasted <i>${blasted.toLocaleString()}</i> · <i>${Math.floor(P.x)+OX} ${Math.floor(P.y)} ${Math.floor(P.z)+OZ}</i>${lit.length?` · Lit <i>${lit.length}</i>`:''}`}
  renderFrame()}

/* ============================ start ============================ */
addEventListener('resize',()=>{camera.aspect=handCam.aspect=innerWidth/innerHeight;camera.updateProjectionMatrix();handCam.updateProjectionMatrix();renderer.setSize(innerWidth,innerHeight)});
addEventListener('pagehide',()=>{saveSP();if(room)room.net.removePlayer(room.code).catch(()=>{})});
document.addEventListener('visibilitychange',()=>{if(document.hidden)saveSP()});
setInterval(()=>{if(room&&inGame){flushNet();sendState(now())}},1000);// keeps you visible while the tab is in the background
generate();dirtyAll();drawHotbar();naturalMobs(12);spawnVillagers();
['resScale','fog','clouds','bright'].forEach(applyS);applyPack();
let pendCreate=null;try{pendCreate=JSON.parse(localStorage.getItem('build:pendCreate')||'null')}catch(e){}
if(pendCreate){localStorage.removeItem('build:pendCreate');setTimeout(()=>startGame(pendCreate.type==='flat'?'flat':'island',{name:pendCreate.name,structures:pendCreate.structures&&typeof pendCreate.structures==='object'?pendCreate.structures:null,inf:pendCreate.inf===true,seed:Number.isInteger(pendCreate.seed)?pendCreate.seed:0}),100)}
if(QS.get('room')&&QS.get('size'))setTimeout(()=>joinRoom(QS.get('room')),600);
show(new URLSearchParams(location.search).get('room')?'mp':'title');
requestAnimationFrame(frame);
window.__build={P,S,world,shapes,get:get,get inf(){return inf},get OX(){return OX},get OZ(){return OZ},infStore,infEdited,infShift,infChunk,infJump,chunks,BORDER,FAR,useFrame,useStand,flushNet,runCommand,deco,get wseed(){return wseed},get cities(){return cities},get extras(){return extras},buildExtra,SOFA,TV,FLOWER_R,FLOWER_Y,LANTERN,PUMPKIN,HAY,RUG,FRAME,STAND,SWORD0,ARMOR0,DOOR,DOORTOP,BED,TABLE,CHAIR,SHELF,CABINET,get city(){return city},get villages(){return villages},explode,lit,remotes,get room(){return room},get mode(){return mode},get phigh(){return phigh},startGame,joinRoom,show,setBlock,idx,TNT,NUKE,MEGA,DRILL,SAND,GRAVEL,OBSIDIAN,mobs,spawnMob,flyers,get SK(){return SK},puppets,get target(){return target},
  BHOLE,BLASTER,ROCKETL,CAR,JETPACK,FIREWORK,cars,carPuppets,rockets,holes,fireworks,spawnCar,enterCar,exitCar,get driving(){return driving},get slots(){return slots},
  select,fireBlaster,keys,updatePlayer,BIRCH,BLEAVES,CHERRY,CLEAVES,GLOWSTONE,FREEZE,LAVATNT,FOREST,LIFT,MAGMA,ICE,SNOW,setWeather,lightning,TABLET,openTablet,placeBlueprint,BP_LIST,get bpPick(){return bpPick},get weather(){return weather},get wk(){return wk},get SKI(){return SKI},skinImgs,act,spawnLit,
  mods:{list:userMods,activate:activateMod,deactivate:deactivateMod,save:saveUserMods,active:activeMods}};
}


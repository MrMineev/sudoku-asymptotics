include style;
int[][] hits={{0,1},{0,2},{1,3},{2,3},{2,4},{2,4}};
real a=21;
for(int s=0;s<6;++s) {
  label("$"+string(s+1)+"$",((s+.5)*a,118),ink);
  for (int i=0;i<5;++i)
    cell((0,0),a,s,4-i,"",ink,s>=4 ? sand : (s==0 ? mint : white));
  for (int i : hits[s]) fill(circle(((s+.5)*a,(4.5-i)*a),3),s>=4 ? ochre : teal);
}
grid((0,0),6,5,7,a);
for(int i=0;i<5;++i) label("$"+string(i+1)+"$",(-11,(4.5-i)*a),ink);
label("symbols",(63,136),ink);
label("marks in each word",(63,-14),ink);
draw((150,52)--(190,52),ink,Arrow(6));
pair[] v={(235,99),(328,99),(235,24),(328,24),(235,-17)};
for(int s=0;s<4;++s) {
  pair p=v[hits[s][0]],q=v[hits[s][1]];
  draw(p--q,teal+1.4bp);
  label("$s="+string(s+1)+"$",(p+q)/2,p.x==q.x ? E : N,teal);
}
for(int s=4;s<6;++s) {
  pair b=(s==4 ? 203 : 267,4);
  draw(v[2]..b..v[4],ochre+1.25bp);
  label("$s="+string(s+1)+"$",b,s==4 ? W : E,ochre);
}
for(int i=0;i<5;++i) {
  filldraw(circle(v[i],9),white,ink+1bp);
  label("$"+string(i+1)+"$",v[i],ink);
}
label("one vertex per word",(280,136),ink);

include style;
real a=24;
string[][] digits={{"1","2","3","4"},{"3","4","1","2"}};
label("Filled band",(48,79),ink);
label("Row words",(220,79),ink);
label("Column words",(367,79),ink);
for (int j=0; j<4; ++j) {
  for(int i=0;i<2;++i) {
    cell((0,0),a,j,1-i,digits[i][j],ink,digits[i][j]=="3" ? sand : white);
    cell((172,0),a,j,1-i,(i+j#2)%2==0 ? "1" : "2",ink,j==2 ? sand : sky);
    cell((319,0),a,j,1-i,string(j%2+1),ink,j==2 ? sand : mint);
  }
  for (int p : new int[]{172,319})
    label("$"+string(j+1)+"$",(p+(j+.5)*a,59),j==2 ? ochre : ink);
}
for (int i=0;i<2;++i) {
  label("$x_"+string(i+1)+"$",(158,36-24*i),ink);
  label("$y_"+string(i+1)+"$",(305,36-24*i),teal);
}
grid((0,0),4,2,2,a);
grid((172,0),4,2,5,a);
grid((319,0),4,2,5,a);
draw((105,24)--(136,24),ink,Arrow(5));
label("Box 1",(24,-12),ink); label("Box 2",(72,-12),ink);
label("indexed by symbol",(220,-12),ink);
label("indexed by symbol",(367,-12),ink);

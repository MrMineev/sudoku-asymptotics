include style;
real a=18;
for (int i=0;i<8;++i)
  for (int j=0;j<12;++j) {
    int v=1+(4*i+floor(i/4)+j)%16;
    cell((0,0),a,j,7-i,"$"+string(v)+"$",v==1 ? ochre : ink,v==1 ? sand : white);
  }
grid((0,0),12,8,4,a);
for (int j=0;j<3;++j)
  label("Stack "+string(j+1),((4*j+2)*a,8*a+12),teal);
for (int i=0;i<2;++i)
  label("Band "+string(i+1),(-5,(6-4*i)*a),W,ink);
draw((12*a+10,0)--(12*a+10,8*a),ink,Arrows(4));
label("$\ell m=8$ rows",(12*a+14,4*a),E,ink);
draw((0,-10)--(12*a,-10),teal,Arrows(4));
label("$km=12$ columns",(6*a,-14),S,teal);

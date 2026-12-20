include style;
int[] offsets={0,3,6,1,4};
real a=21;
for (int i=0;i<5;++i)
  for (int j=0;j<9;++j) {
    int v=1+(offsets[i]+j)%9;
    pen shade=i<3 ? (j<3 ? sky : white) : (j<3 ? sand : mint);
    cell((0,0),a,j,4-i,"$"+string(v)+"$",ink,shade);
  }
grid((0,0),9,5,3,a);
for(int j=0;j<3;++j) {
  label("Stack "+string(j+1),((3*j+1.5)*a,119),ink);
  label("$"+string(j+1)+"$",((j+.5)*a,-12),ochre);
}
label("local columns",(72,-12),E,ochre);
draw((193,74)--(221,74),ink);
label("One complete band",(225,74),E,ink);
draw((193,21)--(221,21),teal);
label("Two more rows",(225,21),E,teal);
label("Forbidden in stack 1",(302,119),ochre);
label("$2,5\mapsto 1\quad 3,6\mapsto 2\quad 4,7\mapsto 3$",(302,100),ochre);

include style;
real a=25;
pair p=(36,0);
label("Choice of kernel",(86,119),ink);
label("Active edges",(315,119),ink);
for(int i=0;i<4;++i) {
  for(int j=0;j<4;++j) {
    bool active=(i==0 || i==2) && (j==1 || j==3);
    cell(p,a,j,3-i,active ? "$K_0$" : "$\Pi$",active ? teal : ink,active ? mint : white);
  }
  label("$B_"+string(i+1)+"$",p+(-16,(3.5-i)*a),ink);
  label("$S_"+string(i+1)+"$",p+((i+.5)*a,-13),ink);
}
grid(p,4,4,5,a);
draw((165,50)--(211,50),ink,Arrow(6));
for (int i : new int[]{0,2})
  for (int j : new int[]{1,3})
    draw((253,87.5-25*i)--(377,87.5-25*j),teal+1.55bp);
for(int i=0;i<4;++i) {
  real y=87.5-25*i;
  filldraw(circle((253,y),4),i%2==0 ? teal : white,ink);
  filldraw(circle((377,y),4),i%2==1 ? teal : white,ink);
  label("$B_"+string(i+1)+"$",(237,y),ink);
  label("$S_"+string(i+1)+"$",(393,y),ink);
}
label("bands",(253,-13),ink);
label("stacks",(377,-13),ink);

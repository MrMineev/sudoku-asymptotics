unitsize(1bp);
defaultpen(fontsize(10pt));
pen ink=rgb("174E62"), teal=rgb("097874"), ochre=rgb("A04619");
pen sky=rgb("D9EDF4"), mint=rgb("D8F0E8"), sand=rgb("FDE9CF");
pen faint=rgb("9DB6BC"), thin=faint+0.45bp;
void grid(pair p,int cols,int rows,int block,real a) {
  for (int i=1;i<cols;++i)
    draw(p+(i*a,0)--p+(i*a,rows*a),i%block==0 ? ink+1.2bp : thin);
  for (int i=1;i<rows;++i)
    draw(p+(0,i*a)--p+(cols*a,i*a),(rows-i)%block==0 ? ink+1.2bp : thin);
  draw(box(p,p+(cols*a,rows*a)),ink+1.1bp);
}
void cell(pair p,real a,int x,int y,string s,pen fg=ink,pen bg=white) {
  pair q=p+(a*x,a*y);
  fill(box(q,q+(a,a)),bg);
  label(s,q+(a/2,a/2),fg);
}

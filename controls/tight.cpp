#include "../src/panel.hpp"
Sweep sw;
using Sol=vector<Sq>;
long long cases=0,integer_solutions=0,real_solutions=0;
int main(){
 for(int H=1;H<=3;++H)for(int W=1;W<=3;++W)for(int mask=1;mask<(1<<(W*H));++mask)for(int L=1;L<=min(W,H);++L)for(int budget=0;budget<=8;++budget){
  Region rg;rg.w[0]=vector<ll>(W,1);rg.w[1]=vector<ll>(H,1);rg.w[2]={L};rg.dimensions();
  for(int i=0;i<W*H;++i)rg.a.push_back((mask>>i)&1);
  Panel p(rg,2,false,0,false,false);
  int maxn=6;
  set<Sol> expected,actual;
  vector<int> board(W*H);for(int i=0;i<W*H;++i)board[i]=!((mask>>i)&1);
  Sol sol;
  function<void(int)> dfs=[&](int cost){
   int id=0;while(id<W*H&&board[id])++id;
   if(id==W*H){auto a=sol;sort(a.begin(),a.end());expected.insert(a);return;}
   if(sol.size()>=maxn)return;
   int x=id%W,y=id/W;
   for(int s=1;s<=L&&x+s<=W&&y+s<=H;++s){
    bool ok=true;for(int b=y;b<y+s;++b)for(int a=x;a<x+s;++a)if(board[b*W+a])ok=false;
    if(!ok)break;
    int c=s==L?(L<min(W,H)?1:0):(x==0||y==0||x+s==W||y+s==H?1:2);
    if(cost+c>budget)continue;
    for(int b=y;b<y+s;++b)for(int a=x;a<x+s;++a)board[b*W+a]=1;
    sol.push_back({x,y,s});dfs(cost+c);sol.pop_back();
    for(int b=y;b<y+s;++b)for(int a=x;a<x+s;++a)board[b*W+a]=0;
   }
  };dfs(0);
  sw.W=p.W;sw.H=p.H;sw.L=p.L;sw.budget=budget;sw.max_tiles=maxn;sw.holes=p.holes;
  sw.save=[&](Face f){
   ++real_solutions;
   ll d=f.d; vector<Rect> rectangles;
   for(auto q:f.v)rectangles.push_back({q.x,q.y,q.x+q.s,q.y+q.s});
   for(auto q:p.holes)rectangles.push_back({q.x*d,q.y*d,q.X*d,q.Y*d});
   for(int j=0;j<int(p.initial.size());++j){auto [x,y]=p.initial[j];ll X=j+1<int(p.initial.size())?p.initial[j+1].first:p.W;if(y)rectangles.push_back({x*d,0,X*d,y*d});}
   Wide area=0;
   for(int i=0;i<int(rectangles.size());++i){auto q=rectangles[i];assert(0<=q.x&&q.x<q.X&&q.X<=p.W*d&&0<=q.y&&q.y<q.Y&&q.Y<=p.H*d);area+=Wide(q.X-q.x)*(q.Y-q.y);
    for(int j=0;j<i;++j){auto r=rectangles[j];assert(q.X<=r.x||r.X<=q.x||q.Y<=r.y||r.Y<=q.y);}}
   assert(area==Wide(p.W)*p.H*d*d);
   Sol z;bool integral=true;
   for(auto q:f.v){if(q.x*p.g%d||q.y*p.g%d||q.s*p.g%d){integral=false;break;}z.push_back({q.x*p.g/d,q.y*p.g/d,q.s*p.g/d});}
   if(integral){sort(z.begin(),z.end());actual.insert(z);}
  };
  sw.run(min(maxn,p.max_spanning),p.initial);
  if(actual!=expected){cerr<<"FAIL "<<W<<' '<<H<<' '<<mask<<' '<<L<<' '<<expected.size()<<' '<<actual.size()<<endl;return 1;}
  ++cases;integer_solutions+=expected.size();
 }
 cout<<"planar cases "<<cases<<" integer solutions "<<integer_solutions<<" rational outputs checked "<<real_solutions<<endl;
 for(int mask=1;mask<(1<<18);++mask){Region r;r.w[0]={1,1,1};r.w[1]={1,1,1};r.w[2]={1,1};r.dimensions();for(int i=0;i<18;++i)r.a.push_back((mask>>i)&1);int n=popcount(unsigned(mask));assert(r.lower()<=n);}
 cout<<"lower bound unit witnesses 262143 passed"<<endl;
}


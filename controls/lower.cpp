#include "../src/region.hpp"
struct C {int x,y,z,s;};
int main(){mt19937 rng(769); long long components=0;int peak=0;
for(int test=0;test<10000;++test){
 vector<C> cubes{{0,0,0,8}};
 int target=1+7*(rng()%7);
 while(int(cubes.size())<target){vector<int>can;for(int i=0;i<int(cubes.size());++i)if(cubes[i].s>1)can.push_back(i);if(can.empty())break;int j=can[rng()%can.size()];auto c=cubes[j];cubes.erase(cubes.begin()+j);int s=c.s/2;for(int z=0;z<2;++z)for(int y=0;y<2;++y)for(int x=0;x<2;++x)cubes.push_back({c.x+x*s,c.y+y*s,c.z+z*s,s});}
 Region r;for(auto &w:r.w)w=vector<ll>(8,1);r.a=vector<unsigned char>(r.dimensions(),0);int tiles=0;
 for(auto c:cubes)if(rng()%4){++tiles;for(int z=c.z;z<c.z+c.s;++z)for(int y=c.y;y<c.y+c.s;++y)for(int x=c.x;x<c.x+c.s;++x)r.a[x+8*y+64*z]=1;}
 if(!tiles)continue;
 int bound=r.lower();assert(bound<=tiles);peak=max(peak,bound);
 r.compress();assert(r.lower()<=tiles);
 int sum=0;auto parts=r.split();for(auto &p:parts)sum+=p.lower();assert(sum<=tiles);components+=parts.size();
}
cout<<"10000 seeded octree/subset trials; component checks "<<components<<" maximum lower bound "<<peak<<"; no bound exceeds explicit cubing count"<<endl;
}

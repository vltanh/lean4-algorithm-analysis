// Number vertices in scan order, so all MA executions are represented.
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

// Each mask is the set of missing edges across one false cut of size k.
// Try all ways to hit the shortest unhit mask. Return whether the budget works.
bool feasible(const vector<unsigned>& masks,unsigned chosen,int left){
  unsigned smallest=0;
  for(auto m:masks) if(!(m&chosen) && (!smallest || popcount(m)<popcount(smallest)))
    smallest=m;
  if(!smallest)return true;
  if(!left)return false;
  for(unsigned x=smallest;x;x&=x-1)
    if(feasible(masks,chosen|(x&-x),left-1))return true;
  return false;
}
int main(){
  cout<<"n,graphs_in_order,valid_MA,positive_lambda,equality_errors,equality_tests,all_tests,optima,cells\n";
  for(int n=2;n<=7;n++){
    int e=n*(n-1)/2;
    vector<unsigned> cuts;
    for(int S=1;S<(1<<(n-1));S++){
      unsigned cut=0;
      for(int j=1,h=0;j<n;j++)for(int i=0;i<j;i++,h++)
        if(((S>>i)^(S>>j))&1)cut|=1u<<h;
      cuts.push_back(cut);
    }
    int worst[7][7];
    for(auto& row:worst)fill(begin(row),end(row),-1);
    uint64_t valid=0,connected=0,bad=0,tests=0,optima=0,cells=0;
    for(unsigned b=0;b<(1u<<e);b++){
      unsigned row[7]={},layers[8]={};
      bool ok=true;
      for(int j=1;j<n&&ok;j++){
        int offset=j*(j-1)/2;
        row[j]=(b>>offset)&((1u<<j)-1);
        for(int i=1;i<j;i++){
          if(popcount(row[j]&((1u<<i)-1))>popcount(row[i])){ok=false;break;}
        }
        int rank=0;
        for(int i=0;i<j;i++)if(row[j]&(1u<<i))layers[++rank]|=1u<<(offset+i);
      }
      if(!ok)continue;
      valid++;
      int lambda=n;
      for(auto c:cuts)lambda=min(lambda,popcount(b&c));
      connected+=(lambda>0);
      unsigned prefix=0;
      for(int k=0;k<n;k++){
        prefix|=layers[k];
        unsigned repair=prefix|layers[k+1];
        int a=min(lambda,k+1);
        assert(popcount(layers[k+1])<=max(0,n-k-1-(a<=k)));
        vector<unsigned> masks;
        for(auto c:cuts){
          int count=popcount(prefix&c);
          assert(count>=min(k,popcount(b&c)));
          if(count<=k && (b&c)!=(prefix&c)){
            assert(count==k);
            masks.push_back((b&c)&~prefix);
          }
          if(popcount(repair&c)<=k)assert((b&c)==(repair&c));
          tests++;
        }
        if(k==lambda && k>0 && !masks.empty())bad++;
        int optimum=0;
        if(!k){
          // Zero cuts agree exactly when the components agree. The number
          // of nontrivial zero cuts up to complement is 2^(components-1)-1.
          unsigned z=1+cuts.size()-masks.size();
          assert(has_single_bit(z));
          optimum=n-1-countr_zero(z);
        }else{
          while(!feasible(masks,0, optimum)){
            ++optimum;
            assert(optimum<=popcount(layers[k+1]));
          }
        }
        assert(optimum<=popcount(layers[k+1]));
        worst[k][a]=max(worst[k][a],optimum);
        optima++;
      }
    }
    for(int k=0;k<n;k++)for(int a=0;a<=min(k+1,n-1);a++){
      assert(worst[k][a]==max(0,n-k-1-(a<=k)));
      cells++;
    }
    cout<<n<<","<<(1u<<e)<<","<<valid<<","<<connected<<","<<bad<<","
        <<tests/n<<","<<tests<<","<<optima<<","<<cells<<"\n";
  }
}

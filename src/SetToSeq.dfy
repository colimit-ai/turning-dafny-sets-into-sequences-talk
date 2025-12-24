import opened Std.Collections.Seq
import opened Std.Relations

ghost predicate SortedBy<T>(lessOrEqual: (T, T) -> bool, xs: seq<T>) {
  forall i, j | 0 <= i < j < |xs| :: lessOrEqual(xs[i], xs[j])
}

ghost function SetToSeqSortedGhost<T(!new)>(xs: set<T>, lessThanOrEq: (T, T) -> bool): (result: seq<T>)
  requires TotalOrdering(lessThanOrEq)
  ensures multiset(result) == multiset(xs)
  ensures SortedBy(lessThanOrEq, result)
{
  var unsorted := SetToSeqGhostFunction(xs);
  MergeSortBy(lessThanOrEq, unsorted)
}

function SetToSeqSorted<T(!new)>(xs: set<T>, lessThanOrEq: (T, T) -> bool): (result: seq<T>)
  requires TotalOrdering(lessThanOrEq)
  ensures multiset(result) == multiset(xs)
  ensures SortedBy(lessThanOrEq, result)
{
  SetToSeqSortedGhost(xs, lessThanOrEq)
} by method {
  var ys := SetToSeqMethod(xs);
  result := MergeSortBy(lessThanOrEq, ys);
  SortedUnique(result, SetToSeqSortedGhost(xs, lessThanOrEq), lessThanOrEq);
  return result;
}

ghost function SetToSeqGhostFunction<T>(xs: set<T>): (result: seq<T>)
  ensures multiset(result) == multiset(xs)
{
  if xs == {} then [] else
    var x :| x in xs;
    [x] + SetToSeqGhostFunction(xs - {x})
}

method SetToSeqMethod<T>(xs: set<T>) returns (result: seq<T>)
  ensures multiset(result) == multiset(xs)
{
  result := [];
  var remaining := xs;
  while remaining != {}
    invariant multiset(result) + multiset(remaining) == multiset(xs)
  {
    var x :| x in remaining;
    result := result + [x];
    remaining := remaining - {x};
  }
}

ghost method SetToSeqGhostMethod<T>(xs: set<T>) 
  returns (result: seq<T>)
  ensures multiset(result) == multiset(xs)
{
  if xs == {} {
    result := [];
  } else {
    var x :| x in xs;
    var rest := SetToSeqGhostMethod(xs - {x});
    result := [x] + rest;
  }
}

ghost method SetToSeqGhostMethodExact<T>(xs: set<T>) 
  returns (result: seq<T>)
  ensures result == SetToSeqGhostFunction(xs)
{
  if xs == {} {
    result := [];
  } else {
    var specResult := SetToSeqGhostFunction(xs);
    var x :| x in xs && x == specResult[0];
    var rest := SetToSeqGhostMethodExact(xs - {x});
    result := [x] + rest;
  }
}

datatype Option<T> = Some(value: T) | None

ghost predicate IsMidpointSpec(x: int, xs: seq<int>) {
  exists xs1, xs2 :: 
    && xs == xs1 + [x] + xs2
    && |xs1| == |xs2|
}

predicate IsMidpoint(x: int, xs: seq<int>) {
  exists i | 0 <= i < |xs| :: 
    && xs[i] == x
    && 2*i + 1 == |xs|
}

ghost predicate HasMidpointSpec(xs: seq<int>) {
  exists x :: IsMidpointSpec(x, xs)
}

predicate HasMidpoint(xs: seq<int>) {
  exists i | 0 <= i < |xs| :: IsMidpoint(xs[i], xs)
}

lemma IsMidpointSatisfiesSpec(x: int, xs: seq<int>)
  ensures IsMidpoint(x, xs) == IsMidpointSpec(x, xs)
{
  if IsMidpoint(x, xs) {
    var i :| 0 <= i < |xs| && xs[i] == x && 2*i + 1 == |xs|;
    assert xs == xs[..i] + [x] + xs[i+1..];
  }
  if IsMidpointSpec(x, xs) {
    var xs1, xs2 :| xs == xs1 + [x] + xs2 && |xs1| == |xs2|;
    assert xs[|xs1|] == x;
  }
}

lemma HasMidpointSatisfiesSpec(xs: seq<int>)
  ensures HasMidpoint(xs) == HasMidpointSpec(xs)
{
  forall x { IsMidpointSatisfiesSpec(x, xs); }
}

ghost function FindMidpointSpec(xs: seq<int>): Option<int> {
  if x :| IsMidpointSpec(x, xs) then Some(x) else None
}

ghost function FindMidpointSpec2(xs: seq<int>): Option<int> {
  if exists x :: IsMidpointSpec(x, xs) then
    var x :| IsMidpointSpec(x, xs);
    Some(x)
  else
    None
}

function FindMidpoint(xs: seq<int>): Option<int> {
  if HasMidpoint(xs) then
    var x :| IsMidpoint(x, xs);
    Some(x)
  else
    None
}

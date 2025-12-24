autoscale: true
footer: 🌪 Colimit
slidenumbers: true

# Turning Dafny Sets into Sequences

### *Speaker: Larry Diehl, [colimit.ai](https://colimit.ai/)*

---

# Chapters

- Ch. 0: Prelude 🏛️
- Ch. 1: Paradise 🏝️
- Ch. 2: Reckoning ⚡️
- Ch. 3: Redemption 🕊️
- Ch. 4: Postlude 🍺

---

# Ch. 0: Prelude 🏛️

---

# Formal Methods Landscape

| Tool      | Category                       | Powered By  | Logic                | Syntax (Paradigm)      | Proof Automation     | Niche                   |
|-----------|----------------------------|-------------|-----------------------|-------------|----------------|--------------------------------|
| TLA+      | Bounded Model Checker      | Reachable Enumeration | Linear Temporal Logic | Logic (Declarative)       | Automatic      | Model high-level Systems       |
| **Dafny** | **Automated Theorem Prover**   | **Satisfiability Modulo Theories**         | **Floyd-Hoare Logic**     | **Code (Imperative)**        | **Semi-Automatic** | **Implement low-level Algorithms** |
| Lean      | Interactive Theorem Prover | Dependent Type Theory         | Intuitionistic Higher-Order Logic | Type Theory (Functional) | Manual         | Verify Math & Type Theory      |

---

# Ch. 1: Paradise 🏝️

---

[.code-highlight: all]
[.code-highlight: 10-14]
```haskell
datatype Account = Account(id: int, email: string, balance: int)

class Bank {
  var accounts: map<int, Account>
  var nextId: int

  predicate Valid() 
    reads this

  method ChangeBalance(id: int, amount: int) 
    returns (result: Result<int, string>)
    requires Valid()
    modifies this
    ensures Valid()
}
```

---

```haskell
datatype Account = Account(id: int, email: string, balance: int)

var accounts: map<int, Account>

predicate Valid() reads this {
  forall id <- accounts :: 
    && id == accounts[id].id
    && accounts[id].balance >= 0
    && accounts[id].email != ""
}
```

---

[.code-highlight: 5]
```haskell
datatype Account = Account(id: int, email: string, balance: int)

var accounts: map<int, Account>

function Valid(): bool reads this {
  forall id <- accounts :: 
    && id == accounts[id].id
    && accounts[id].balance >= 0
    && accounts[id].email != ""
}
```

---

```haskell
method ChangeBalance(id: int, amount: int) 
  returns (result: Result<int, string>)
  requires Valid()
  modifies this
  ensures Valid()
{
  if !(id in accounts) {
    return Err("Account not found");
  }

  var oldAccount := accounts[id];
  var newBalance := oldAccount.balance + amount;

  if newBalance < 0 {
    return Err("Insufficient funds");
  }
  var newAccount := oldAccount.(balance := newBalance);
  accounts := accounts[id := newAccount];
  return Ok(newBalance);
}
```

---

[.column]
[.code-highlight: 7-9, 14-16, 17-18]

```haskell
method ChangeBalance(id: int, amount: int) 
  returns (result: Result<int, string>)
  requires Valid()
  modifies this
  ensures Valid()
{
  if !(id in accounts) {
    return Err("Account not found");
  }

  var oldAccount := accounts[id];
  var newBalance := oldAccount.balance + amount;

  if newBalance < 0 {
    return Err("Insufficient funds");
  }
  var newAccount := oldAccount.(balance := newBalance);
  accounts := accounts[id := newAccount];
  return Ok(newBalance);
}
```

[.column]
[.code-highlight: 3-5]

```haskell
predicate Valid() reads this {
  forall id <- accounts :: 
    && id == accounts[id].id
    && accounts[id].balance >= 0
    && accounts[id].email != ""
}
```

---

# Anything else we could mess up?

---

[.code-highlight: 2, 6-8, 20-22]

```haskell
method ChangeBalance(id: int, amount: int) 
  returns (result: Result<int, string>)
  requires Valid()
  modifies this
  ensures Valid()
  ensures result.Ok? ==>
    && id in accounts
    && result.value == accounts[id].balance
{
  if !(id in accounts) {
    return Err("Account not found");
  }

  var oldAccount := accounts[id];
  var newBalance := oldAccount.balance + amount;

  if newBalance < 0 {
    return Err("Insufficient funds");
  }
  var newAccount := oldAccount.(balance := newBalance);
  accounts := accounts[id := newAccount];
  return Ok(newBalance);
}
```

---

# Why Functional Programming Matters

---

# (Pure) Functions 
## can be REUSED both in logical _specifications_ and in procedural _implementations_!

---

[.column]
[.code-highlight: 3, 5, 16-20]
```haskell
method ChangeBalance(id: int, amount: int) 
  returns (result: Result<int, string>)
  requires Valid()
  modifies this
  ensures Valid()
{
  if !(id in accounts) {
    return Err("Account not found");
  }

  var oldAccount := accounts[id];
  var newBalance := oldAccount.balance + amount;

  var oldAccounts := accounts;
  var newAccount := oldAccount.(balance := newBalance);
  accounts := accounts[id := newAccount];
  if !Valid() {
    accounts := oldAccounts;
    return Err("Invalid account");
  }
  return Ok(newBalance);
}
}
```

[.column]
[.code-highlight: 1-2]
```haskell
function Valid(): bool reads this {
  forall id <- accounts :: 
    && id == accounts[id].id
    && accounts[id].balance >= 0
    && accounts[id].email != ""
}
```

---

# Ch. 2: Reckoning ⚡️

## `SetToSeq<T>(xs: set<T>): seq<T>`

---

# Dafny's Zoo of Languages
## Put on your seatbelts 🏎️💨

---

# Dafny's Executable Languages

[.column]
## Predicates & Functions[^1]
- used to write specifications and implementations
- can be (purely) relational and functional

[.column]

## Methods
- used to write (optimized) implementations
- can be procedural, imperative (mutable), non-terminating, and non-deterministic

[^1]: Dafny actually even has codata, corecursion, greatest predicates, and coinduction

---

# Dafny's Non-Executable Languages

[.column]
## Ghost predicates & functions 
- can be used to write specifications
- can be declarative (logical)

[.column]
## Ghost methods 
- can be used to write proofs
- can be logical, tactical, and imperative (mutable)

## Lemmas
- can be used to write proofs
- can be logical, tactical, and pure

---

# [Un]Bounded Quantification

```haskell
// [1, 2, 3, 4, 5]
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
```

---

# Manually Proving Correctness

[.code-highlight: 1-2]
```haskell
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
```

---

# Playing the Same Trick Twice

```haskell
ghost predicate HasMidpointSpec(xs: seq<int>) {
  exists x :: IsMidpointSpec(x, xs)
}

predicate HasMidpoint(xs: seq<int>) {
  exists i | 0 <= i < |xs| :: IsMidpoint(xs[i], xs)
}
```

---

# Proofs are Compositional!

```haskell
lemma HasMidpointSatisfiesSpec(xs: seq<int>)
  ensures HasMidpoint(xs) == HasMidpointSpec(xs)
{
  forall x { IsMidpointSatisfiesSpec(x, xs); }
}
```

---

# Var-Such-That [Unique] Existence

```haskell
ghost function FindMidpointSpec(xs: seq<int>): Option<int> {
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
```

---

[.code-highlight: 9-11]
```haskell
ghost function FindMidpointSpec(xs: seq<int>): Option<int> {
  if exists x :: IsMidpointSpec(x, xs) then
    var x :| IsMidpointSpec(x, xs);
    Some(x)
  else
    None
}

ghost function FindMidpointSpec2(xs: seq<int>): Option<int> {
  if x :| IsMidpointSpec(x, xs) then Some(x) else None
}
```

---

# Ch. 3: Redemption 🕊️

## `SetToSeq<T>(xs: set<T>): seq<T>`

---

[.code-highlight: all]
[.code-highlight: 1-7]
[.code-highlight: 9-21]

```haskell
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
```

---

[.code-highlight: 1-8]
```haskell
ghost function SetToSeqSortedGhost<T(!new)>(xs: set<T>, lessThanOrEq: (T, T) -> bool): (result: seq<T>)
  requires TotalOrdering(lessThanOrEq)
  ensures multiset(result) == multiset(xs)
  ensures SortedBy(lessThanOrEq, result)
{
  var unsorted := SetToSeqGhostFunction(xs);
  MergeSortBy(lessThanOrEq, unsorted)
}

function MergeSortBy<T(!new)>(lessThanOrEq: (T, T) -> bool, a: seq<T>): (result :seq<T>)
    requires TotalOrdering(lessThanOrEq)
    ensures multiset(a) == multiset(result)
    ensures SortedBy(lessThanOrEq, result)

ghost predicate SortedBy<T>(lessOrEqual: (T, T) -> bool, xs: seq<T>) {
  forall i, j | 0 <= i < j < |xs| :: lessOrEqual(xs[i], xs[j])
}

ghost predicate TotalOrdering<T(!new)>(relation: (T, T) -> bool) {
  && Reflexive(relation)
  && AntiSymmetric(relation)
  && Transitive(relation)
  && StronglyConnected(relation)
}
```

---

![](./conspiracy-meme.jpeg)

---

# Function by Method

```haskell
function SetToSeqSorted<T(!new)>(xs: set<T>, 
  lessThanOrEq: (T, T) -> bool): (result: seq<T>)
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
```

---

# Ch. 4: Postlude 🍺

---

# What We Learned

1. Dafny's is the perfect blend of code and free verification, when it works
2. The cost of its ATP is primitives types being those of SMT
3. Beneath the surface, there's a wild zoo of sub-languages with different tradeoffs
4. Advanced and expressive features can help pay the cost

---

# Questions?

*Please reach out if you are interested in learning how to specify, model, and verify applications via early access to Colimit Spec or Colimit Code!* 🙂
<br>

Email: nycsystems@colimit.ai
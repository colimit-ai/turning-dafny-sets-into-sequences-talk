predicate Foo() {
  // exists n: int :: n > 0 // && n < 100
  var n:| n > 0 && n < 2;
  n == 0
}

ghost function Bar(): int {
  var n :| n > 0; // && n < 0;
  n
}

method Baz() returns (result: int) {
  var n :| n > 0;
  return n;
}

module BankAccount {

  datatype Result<T, E> = Ok(value: T) | Err(error: E)

  datatype Account = Account(id: int, email: string, balance: int)

  class HoareLogic {
    var num: int

    method IncrementBy(n: int) returns (result: int)
      requires n > 0
      modifies this
      ensures num > old(num)
      ensures result == num
    {
      num := num + n;
      return num;
    }

    method IncrementByLoop(n: int) returns (result: int)
      requires n > 0
      modifies this
      ensures num == old(num) + n
      ensures result == num
    {
      var remaining := n;
      while remaining > 0
        invariant 0 <= remaining <= n
        invariant num == old(num) + (n - remaining)
      {
        num := num + 1;
        remaining := remaining - 1;
      }
      return num;
    }
  }

  class Bank {
    var accounts: map<int, Account>
    var nextId: int

    constructor() {
      accounts := map[];
      nextId := 0;
    }

    predicate Tester() reads this {
      forall n :: -100 <= n < 100 ==>
        n * 2 > 0
    }

    predicate Valid() reads this {
      forall id <- accounts :: 
        && id == accounts[id].id
        && accounts[id].balance >= 0
        && accounts[id].email != ""
    }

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

    method ChangeBalanceUsingValid(id: int, amount: int) 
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

}
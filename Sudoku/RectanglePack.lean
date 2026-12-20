module

public import Sudoku.RectangleCircuit

/-! # Packing the leading part of a three-variable integer circuit

Reverse the degree in `m` (and, at slope one, in `d` as well).
The other two exponents are retained in lower places within each block.
-/

namespace Sudoku.Rect.Circuit
@[expose] public section

def height : Circuit → ℕ
  | num n => n
  | var _ => 1
  | plus a b | minus a b => height a + height b
  | times a b => height a * height b

def degree (s : Fin 3 → ℕ) : Circuit → ℕ
  | num _ => 0
  | var i => s i
  | plus a b | minus a b => max (degree s a) (degree s b)
  | times a b => degree s a + degree s b

def slope (q : ℕ) : Fin 3 → ℕ := ![1,q,0]

def shift (B r i j x : ℕ) := if j ≤ i then x else x * B^(r * (j-i))

def encode (q B L r : ℕ) : Circuit → ℕ
  | num n => n
  | var i => B ^ (![0,1,10] i : ℕ)
  | plus a b =>
    (shift B r (degree (slope q) a) (degree (slope q) b) (encode q B L r a) +
     shift B r (degree (slope q) b) (degree (slope q) a) (encode q B L r b)) % L
  | minus a b =>
    (shift B r (degree (slope q) a) (degree (slope q) b) (encode q B L r a) +
     (L - shift B r (degree (slope q) b) (degree (slope q) a) (encode q B L r b) % L)) % L
  | times a b => (encode q B L r a * encode q B L r b) % L

end
end Sudoku.Rect.Circuit

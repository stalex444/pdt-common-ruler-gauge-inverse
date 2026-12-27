module
public import Mathlib
@[expose] public section

namespace GaugeOrders

/-- Three rows in the cubic basis, each in the quartic power basis. -/
abbrev Row := ℤ × ℤ × ℤ × ℤ
abbrev V := Row × Row × Row
def one : V := ((1,0,0,0),0,0)

/-- Multiplication by q, using q^4 = q + 1. -/
def shift (x : Row) : Row :=
  (x.2.2.2, x.1 + x.2.2.2, x.2.1, x.2.2.1)

/-- Multiplication by r, using r^3 = r + 1. -/
def cubic (x : V) : V := (x.2.2, x.1 + x.2.2, x.2.1)
def quartic (x : V) : V := (shift x.1,shift x.2.1,shift x.2.2)
def ruler (x : V) : V := cubic (quartic x)

/-- Multiply by a separable element (a + br + cr²)(d + eq + fq² + gq³). -/
def rowAct (d e f g : ℤ) (x : Row) : Row :=
  d • x + e • shift x + f • shift (shift x) + g • shift (shift (shift x))
def act (a b c d e f g : ℤ) (x : V) : V :=
  let z := (rowAct d e f g x.1,rowAct d e f g x.2.1,rowAct d e f g x.2.2)
  a • z + b • cubic z + c • cubic (cubic z)

/-- r^15 q^15 in reduced coordinates. -/
def E : V → V := act 12 21 16 3 6 4 2
/-- r^3 (q-1) q^(-4) in reduced coordinates. -/
def W : V → V := act 1 1 0 (-3) 2 (-2) 2
/-- r^17 (q-1)^3 q^(-5) in reduced coordinates. -/
def T : V → V := act 21 37 28 13 (-7) 8 (-9)

/-- The smallest additive subgroup containing 1 and stable under both actions.
It allows mixed words of arbitrary length, with arbitrary integer coefficients. -/
inductive Reach (A B : V → V) : V → Prop
  | start : Reach A B one
  | left {x} : Reach A B x → Reach A B (A x)
  | right {x} : Reach A B x → Reach A B (B x)
  | combine (k : ℤ) {x y} : Reach A B x → Reach A B y → Reach A B (k • x + y)

/-- Label group for precision m. Zero represents integral precision. -/
abbrev TagRow (m : ℕ) := Fin (Nat.gcd 4 m) × Fin (Nat.gcd 2 m) × Fin (Nat.gcd 2 m)
abbrev Tag (m : ℕ) := TagRow m × TagRow m × TagRow m

def residue (d m : ℕ) [NeZero d] (x : ℤ) : Fin (Nat.gcd d m) :=
  ⟨(x % (Nat.gcd d m : ℤ)).toNat,
    (Int.toNat_lt' (Nat.gcd_pos_of_pos_left m (NeZero.pos d))).mpr
      (Int.emod_lt_of_pos x (Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left m (NeZero.pos d))))⟩

def label (m : ℕ) (x : Row) : TagRow m :=
  (residue 4 m (x.2.1-x.2.2.2),residue 2 m x.2.2.1,residue 2 m x.2.2.2)
def tag (m : ℕ) (x : V) : Tag m := (label m x.1,label m x.2.1,label m x.2.2)
def equivalent (m : ℕ) (x y : V) : Prop :=
  ∃ z : V, Reach E W (x-y-(m:ℤ) • z)

/-- A row has only its constant term left on reduction modulo two. -/
def collapsed (x : Row) : Prop :=
  x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0
def cubicOnly (x : V) : Prop := collapsed x.1 ∧ collapsed x.2.1 ∧ collapsed x.2.2

noncomputable section
def weak (a b : ℝ) := (1-1/b)/(b/a)^3
def strong (a b : ℝ) := (1-1/b)^3/(4*(1-1/a)^3*(b/a)^2)
def ratio (a b : ℝ) (p : ℕ) := (a*b)^p * weak a b ^ 6 / (4 * strong a b)^2
end

/-- The two-generator lattice and its three integral completions. -/
theorem integral_classification (x : V) :
    (Reach E W x ↔
      (4 ∣ x.1.2.1-x.1.2.2.2 ∧ 2 ∣ x.1.2.2.1 ∧ 2 ∣ x.1.2.2.2) ∧
      (4 ∣ x.2.1.2.1-x.2.1.2.2.2 ∧ 2 ∣ x.2.1.2.2.1 ∧ 2 ∣ x.2.1.2.2.2) ∧
      (4 ∣ x.2.2.2.1-x.2.2.2.2.2 ∧ 2 ∣ x.2.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.2)) ∧
    Reach E T x ∧ Reach W T x ∧ Reach ruler W x := by
  sorry

/-- Exact correction alphabet at every modulus, including integral precision at zero. -/
theorem sharp_correction (m : ℕ) :
    (∀ x y, equivalent m x y ↔ tag m x = tag m y) ∧
    Function.Surjective (tag m) ∧
    Fintype.card (Tag m) = Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 ∧
    ∀ (α : Type) [Fintype α] (f : V → α), (∀ x y, f x = f y → equivalent m x y) →
      Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 ≤ Fintype.card α := by
  sorry

/-- Complete loss of nonconstant quartic coordinates modulo two. -/
theorem binary_period (p : ℕ) :
    (∀ x, Reach (ruler^[p]) W x → cubicOnly x) ↔ 15 ∣ p := by
  sorry

/-- The reduced actions equal the declared multiplication operators. -/
theorem operator_identification (x : V) :
    E x = (ruler^[15]) x ∧
    (quartic^[4]) (W x) = (cubic^[3]) (quartic x - x) ∧
    (quartic^[5]) (T x) = (cubic^[17]) (((fun z => quartic z - z)^[3]) x) := by
  sorry

/-- Two converses for the gauge ratio on the positive branch. -/
theorem ratio_characterization (a b : ℝ) (ha : 1<a) (hb : 1<b) :
    (ratio a b 15 = b/a ↔ a^3 = a+1) ∧
    (a^3 = a+1 → (weak a b * b^4 = a^3 * (b-1) ∧
      4 * strong a b * b^5 = a^17 * (b-1)^3) ∧
      ∀ p : ℕ, (ratio a b p = b/a ↔ p = 15)) := by
  sorry

end GaugeOrders

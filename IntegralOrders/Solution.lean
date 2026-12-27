module
public import Correction
public import Binary
public import Operators
@[expose] public section
namespace GaugeOrders

/-- The two-generator lattice and its three integral completions. -/
theorem integral_classification (x : V) :
    (Reach E W x ↔
      (4 ∣ x.1.2.1-x.1.2.2.2 ∧ 2 ∣ x.1.2.2.1 ∧ 2 ∣ x.1.2.2.2) ∧
      (4 ∣ x.2.1.2.1-x.2.1.2.2.2 ∧ 2 ∣ x.2.1.2.2.1 ∧ 2 ∣ x.2.1.2.2.2) ∧
      (4 ∣ x.2.2.2.1-x.2.2.2.2.2 ∧ 2 ∣ x.2.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.2)) ∧
    Reach E T x ∧ Reach W T x ∧ Reach ruler W x := by
  refine ⟨lattice x,?_⟩
  rcases x with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩⟩
  exact ⟨ET.generate a b c d e f g h i j k l,WT.generate a b c d e f g h i j k l,
    UW.generate a b c d e f g h i j k l⟩

/-- Exact correction alphabet at every modulus, including integral precision at zero. -/
theorem sharp_correction (m : ℕ) :
    (∀ x y, equivalent m x y ↔ tag m x = tag m y) ∧
    Function.Surjective (tag m) ∧
    Fintype.card (Tag m) = Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 ∧
    ∀ (α : Type) [Fintype α] (f : V → α), (∀ x y, f x = f y → equivalent m x y) →
      Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 ≤ Fintype.card α := by
  exact ⟨correction m,onto m,count m,fun _ _ f hf => bound m f hf⟩

/-- Complete loss of nonconstant quartic coordinates modulo two. -/
theorem binary_period (p : ℕ) :
    (∀ x, Reach (ruler^[p]) W x → cubicOnly x) ↔ 15 ∣ p := by
  exact binary p

/-- The reduced actions equal the declared multiplication operators. -/
theorem operator_identification (x : V) :
    E x = (ruler^[15]) x ∧
    (quartic^[4]) (W x) = (cubic^[3]) (quartic x - x) ∧
    (quartic^[5]) (T x) = (cubic^[17]) (((fun z => quartic z - z)^[3]) x) := by
  exact ⟨fifteen x,weak_op x,strong_op x⟩

/-- Two converses for the gauge ratio on the positive branch. -/
theorem ratio_characterization (a b : ℝ) (ha : 1<a) (hb : 1<b) :
    (ratio a b 15 = b/a ↔ a^3 = a+1) ∧
    (a^3 = a+1 → (weak a b * b^4 = a^3 * (b-1) ∧
      4 * strong a b * b^5 = a^17 * (b-1)^3) ∧
      ∀ p : ℕ, (ratio a b p = b/a ↔ p = 15)) := by
  exact ⟨readback a b ha hb,fun h => ⟨normalization a b ha hb h,rigidity a b ha hb h⟩⟩

end GaugeOrders

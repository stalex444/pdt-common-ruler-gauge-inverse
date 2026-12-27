module
public import Orders
public import Certificates
@[expose] public section

namespace GaugeOrders
set_option maxHeartbeats 1200000

theorem lattice (x : V) : Reach E W x ↔ Good x := by
  refine ⟨within,?_⟩
  rcases x with ⟨a,b,c⟩
  intro h
  obtain ⟨a0,a1,a2,a3,ra⟩ := row_form (x:=a) h.1
  obtain ⟨b0,b1,b2,b3,rb⟩ := row_form (x:=b) h.2.1
  obtain ⟨c0,c1,c2,c3,rc⟩ := row_form (x:=c) h.2.2
  rw [ra,rb,rc]
  exact EW.generate _ _ _ _ _ _ _ _ _ _ _ _

theorem bezout (d m : ℕ) (x : ℤ) :
    (↑(Nat.gcd d m) : ℤ) ∣ x ↔ ∃ z : ℤ, (d:ℤ) ∣ x-m*z := by
  have hd : (d:ℤ).gcd m = Nat.gcd d m := by simp [Int.gcd_def]
  rw [← hd]
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨(d:ℤ).gcdB m * y,(d:ℤ).gcdA m * y,?_⟩
    rw [Int.gcd_eq_gcd_ab]
    ring
  · rintro ⟨z,hz⟩
    have f := dvd_trans (Int.gcd_dvd_left d m) hz
    have g := dvd_mul_of_dvd_left (Int.gcd_dvd_right (d:ℤ) m) z
    simpa using dvd_add f g

theorem same (d m : ℕ) [NeZero d] (x y : ℤ) :
    residue d m x = residue d m y ↔ ∃ z : ℤ, (d:ℤ) ∣ (x-y)-m*z := by
  have h : (0:ℤ) < Nat.gcd d m := by
    exact_mod_cast Nat.gcd_pos_of_pos_left m (NeZero.pos d)
  rw [← bezout,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  simp only [residue,Fin.ext_iff]
  have := Int.emod_nonneg x h.ne'
  have := Int.emod_nonneg y h.ne'
  omega

theorem row_class (m : ℕ) (x y : Row) :
    label m x = label m y ↔ ∃ z : Row, GoodRow (x-y-(m:ℤ) • z) := by
  simp only [label, Prod.mk.injEq, same, GoodRow, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    refine ⟨(0,a+c,b,c),?_,hb,hc⟩
    convert ha using 1
    ring
  · rintro ⟨⟨_,a,b,c⟩,ha,hb,hc⟩
    refine ⟨⟨a-c,?_⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    convert ha using 1
    ring

theorem correction (m : ℕ) (x y : V) :
    equivalent m x y ↔ tag m x = tag m y := by
  simp only [equivalent,lattice,Good,tag,Prod.mk.injEq,row_class,Prod.fst_sub,
    Prod.snd_sub,Prod.smul_fst,Prod.smul_snd]
  constructor
  · rintro ⟨⟨a,b,c⟩,ha,hb,hc⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    exact ⟨(a,b,c),ha,hb,hc⟩

def sample (m : ℕ) (v : TagRow m) : Row :=
  (0,(v.1.val:ℤ)+v.2.2.val,v.2.1.val,v.2.2.val)
theorem takeback (d m : ℕ) [NeZero d] (x : Fin (d.gcd m)) :
    residue d m x.val = x := by
  simp only [residue,Fin.ext_iff]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem correct_sample (m : ℕ) (v : TagRow m) : label m (sample m v) = v := by
  simp only [label,sample,add_sub_cancel_right,takeback]

theorem onto (m : ℕ) : Function.Surjective (tag m) := by
  rintro ⟨a,b,c⟩
  exact ⟨(sample m a,sample m b,sample m c),by simp only [tag,correct_sample]⟩

theorem count (m : ℕ) : Fintype.card (Tag m) = Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 := by
  simp only [Tag,TagRow,Fintype.card_prod,Fintype.card_fin]
  ring

theorem bound (m : ℕ) {α : Type} [Fintype α] (f : V → α)
    (h : ∀ x y, f x = f y → equivalent m x y) :
    Nat.gcd 4 m ^ 3 * Nat.gcd 2 m ^ 6 ≤ Fintype.card α := by
  obtain ⟨g,hg⟩ := Function.surjective_iff_hasRightInverse.mp (onto m)
  rw [← count]
  apply Fintype.card_le_of_injective (f ∘ g)
  intro x y hxy
  have := (correction m _ _).mp (h _ _ hxy)
  rwa [hg x,hg y] at this
end GaugeOrders

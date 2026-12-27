module
public import CoreOrders
@[expose] public section

namespace GaugeOrders
set_option maxHeartbeats 1200000
def GoodRow (x : Row) : Prop :=
  4 ∣ x.2.1 - x.2.2.2 ∧ 2 ∣ x.2.2.1 ∧ 2 ∣ x.2.2.2
def Good (x : V) : Prop := GoodRow x.1 ∧ GoodRow x.2.1 ∧ GoodRow x.2.2

theorem GoodRow.add {x y : Row} (h : GoodRow x) (g : GoodRow y) : GoodRow (x+y) := by
  simp only [GoodRow,Prod.fst_add,Prod.snd_add] at *
  exact ⟨by rw [add_sub_add_comm]; exact dvd_add h.1 g.1,
    dvd_add h.2.1 g.2.1, dvd_add h.2.2 g.2.2⟩

theorem GoodRow.mul (k : ℤ) {x : Row} (h : GoodRow x) : GoodRow (k • x) := by
  simp only [GoodRow,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  exact ⟨by rw [← mul_sub];exact dvd_mul_of_dvd_right h.1 _,
    dvd_mul_of_dvd_right h.2.1 _, dvd_mul_of_dvd_right h.2.2 _⟩

theorem Good.mul (k : ℤ) {x : V} (h : Good x) : Good (k • x) :=
  ⟨h.1.mul k,h.2.1.mul k,h.2.2.mul k⟩
theorem Good.add {x y : V} (h : Good x) (g : Good y) : Good (x+y) :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.add g.2.2⟩
theorem Good.step {x : V} (h : Good x) : Good (cubic x) :=
  ⟨h.2.2,h.1.add h.2.2,h.2.1⟩

theorem preserve (a b c d e f g : ℤ) (hr : ∀ x, GoodRow x → GoodRow (rowAct d e f g x))
    {x : V} (h : Good x) : Good (act a b c d e f g x) := by
  have s : Good (rowAct d e f g x.1,rowAct d e f g x.2.1,rowAct d e f g x.2.2) :=
    ⟨hr _ h.1,hr _ h.2.1,hr _ h.2.2⟩
  exact ((s.mul a).add (s.step.mul b)).add (s.step.step.mul c)

theorem within {x : V} (h : Reach E W x) : Good x := by
  induction h with
  | start => norm_num [Good,GoodRow,one]
  | left _ ih =>
    refine preserve _ _ _ _ _ _ _ ?_ ih
    intro x hx
    simp only [GoodRow,rowAct,shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at *
    refine ⟨?_,?_,?_⟩ <;> omega
  | right _ ih =>
    refine preserve _ _ _ _ _ _ _ ?_ ih
    intro x hx
    simp only [GoodRow,rowAct,shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at *
    refine ⟨?_,?_,?_⟩ <;> omega
  | combine k _ _ ih jh => exact (ih.mul k).add jh

theorem row_form {x : Row} (h : GoodRow x) :
    ∃ a b c d : ℤ, x = (a,4*b+2*d,2*c,2*d) := by
  rcases x with ⟨u,v,w,z⟩
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  change v-z=4*b at hb
  change w=2*c at hc
  change z=2*d at hd
  exact ⟨u,b,c,d,by simp only [Prod.mk.injEq]; exact ⟨trivial,by omega,hc,hd⟩⟩

theorem readback (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
    ratio a b 15 = b/a ↔ a^3 = a+1 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have am : 0 < a-1 := by linarith
  have bm : 0 < b-1 := by linarith
  have h : ratio a b 15 = b/a * (a^4*(a-1))^6 := by
    unfold ratio strong weak
    rw [show 1-1/b=(b-1)/b by field_simp,show 1-1/a=(a-1)/a by field_simp]
    field_simp
  rw [h]
  have h1 : 0 < b/a := by positivity
  have h2 : 0 < a^4*(a-1) := by positivity
  have h3 : 0 < a^2-a+1 := by nlinarith [sq_nonneg (a-1)]
  have hp : a^4*(a-1)-1=(a^3-a-1)*(a^2-a+1) := by ring
  constructor
  · intro h0
    have h4 := (mul_left_cancel₀ h1.ne' (h0.trans (mul_one (b/a)).symm))
    have h5 : a^4*(a-1) = 1 := by
      rcases lt_trichotomy (a^4*(a-1)) 1 with l|l|l
      · exact False.elim ((pow_lt_pow_left₀ l h2.le (by decide : 6 ≠ 0)).ne (by simpa using h4))
      · exact l
      · exact False.elim ((pow_lt_pow_left₀ l zero_le_one (by decide : 6 ≠ 0)).ne (by simpa using h4.symm))
    have := (mul_eq_zero.mp (show (a^3-a-1)*(a^2-a+1) = 0 by linarith)).resolve_right h3.ne'
    linarith
  · intro h0
    rw [show a^4*(a-1) = 1 by rw [h0] at hp; linarith]
    ring

theorem rigidity (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (hc : a^3=a+1) (p : ℕ) :
    ratio a b p = b/a ↔ p = 15 := by
  have w : 1 < a*b := one_lt_mul_of_lt_of_le ha hb.le
  have h := (readback a b ha hb).mpr hc
  rw [← h]
  unfold ratio at *
  rw [mul_div_assoc] at h
  have z : weak a b ^ 6 / (4 * strong a b)^2 ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    have : 0 < b/a := div_pos (by linarith) (by linarith)
    linarith
  rw [mul_div_assoc,mul_div_assoc]
  exact (mul_left_inj' z).trans (pow_right_strictMono₀ w).injective.eq_iff

end GaugeOrders

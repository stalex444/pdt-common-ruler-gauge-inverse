module
public import CoreOrders
@[expose] public section
namespace GaugeOrders
set_option maxHeartbeats 3000000

theorem fifteen (x : V) : E x = (ruler^[15]) x := by
  ext <;> norm_num [E,act,rowAct,shift,cubic,quartic,ruler,Function.iterate_succ_apply'] <;> ring

theorem next_period (x : V) : cubicOnly (E x) ↔ cubicOnly x := by
  have aux : cubicOnly (E x) ↔ cubicOnly (cubic x) := by
    simp only [cubicOnly,collapsed,E,act,rowAct,cubic,shift,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    repeat' apply and_congr
    all_goals omega
  rw [aux]
  simp only [cubicOnly,collapsed,cubic,Prod.fst_add,Prod.snd_add]
  omega

theorem weak_step (x : V) (h : cubicOnly x) : cubicOnly (W x) := by
  simp only [cubicOnly,collapsed,W,act,rowAct,cubic,shift,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  exact ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩

theorem affine (k : ℤ) {x y : Row} (h : collapsed x) (g : collapsed y) : collapsed (k • x + y) := by
  simp only [collapsed,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  have a (u v : ℤ) (h1 : u%2=0) (h2 : v%2=0) : (k*u+v)%2=0 := by
    rw [Int.add_emod,Int.mul_emod,h1,h2]; norm_num
  exact ⟨a _ _ h.1 g.1,a _ _ h.2.1 g.2.1,a _ _ h.2.2 g.2.2⟩

theorem periods (n : ℕ) (x : V) : cubicOnly ((ruler^[15*n]) x) ↔ cubicOnly x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply,← fifteen,next_period,ih]

theorem detect (n : ℕ) (h : cubicOnly ((ruler^[n]) one)) : 15 ∣ n := by
  have ha : cubicOnly ((ruler^[n%15]) one) := by
    rw [← periods (n/15),← Function.iterate_add_apply,Nat.div_add_mod]
    exact h
  have small (k : ℕ) (hk : k < 15) : cubicOnly ((ruler^[k]) one) → k = 0 := by
    interval_cases k <;> norm_num [cubicOnly,collapsed,ruler,quartic,cubic,shift,
      Function.iterate_succ_apply',one]
  exact Nat.dvd_of_mod_eq_zero (small _ (Nat.mod_lt _ (by decide)) ha)

theorem binary (p : ℕ) :
    (∀ x, Reach (ruler^[p]) W x → cubicOnly x) ↔ 15 ∣ p := by
  constructor
  · intro h
    exact detect _ (h _ (Reach.left Reach.start))
  · rintro ⟨n,rfl⟩ x hx
    induction hx with
    | start => norm_num [cubicOnly,collapsed,one]
    | left _ ih => exact (periods _ _).mpr ih
    | right _ ih => exact weak_step _ ih
    | combine k _ _ h g =>
      exact ⟨affine k h.1 g.1,affine k h.2.1 g.2.1,affine k h.2.2 g.2.2⟩

end GaugeOrders

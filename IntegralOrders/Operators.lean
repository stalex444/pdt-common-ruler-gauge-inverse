module
public import CoreOrders
@[expose] public section
namespace GaugeOrders

set_option maxHeartbeats 3000000

theorem weak_op (x : V) :
    (quartic^[4]) (W x) = (cubic^[3]) (quartic x - x) := by
  ext <;> norm_num [W, act, rowAct, shift, quartic, cubic, Function.iterate_succ_apply'] <;> ring

theorem cub17 (x : V) :
    (cubic^[17]) x = (21:ℤ) • x + (37:ℤ) • cubic x + (28:ℤ) • cubic (cubic x) := by
  ext <;> norm_num [cubic, Function.iterate_succ_apply'] <;> ring

theorem strong_op (x : V) :
    (quartic^[5]) (T x) = (cubic^[17]) (((fun z => quartic z - z)^[3]) x) := by
  rw [cub17]
  ext <;> norm_num [T, act, rowAct, shift, quartic, cubic, Function.iterate_succ_apply'] <;> ring

theorem normalization (a b : ℝ) (ha : 1<a) (hb : 1<b) (h : a^3=a+1) :
    weak a b * b^4 = a^3 * (b-1) ∧
    4 * strong a b * b^5 = a^17 * (b-1)^3 := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have ha5 : 1-1/a = 1/a^5 := by
    field_simp
    linear_combination (a^2-a+1)*h
  constructor
  · unfold weak
    field_simp
  · unfold strong
    rw [ha5]
    field_simp

end GaugeOrders

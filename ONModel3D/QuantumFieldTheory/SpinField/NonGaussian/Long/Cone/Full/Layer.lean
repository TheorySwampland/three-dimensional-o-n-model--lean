module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Nest
public import Mathlib.Algebra.BigOperators.Intervals

/-! The mean of many nested shells. Its potential on the shell of index j is close to j/m, so the chains of one, two and three marks have the values one, one half and one sixth of an ordered integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State
open Height.Wave (Space)
open scoped Topology
variable {U g : Space → ℝ} {ε C : ℝ} {m j : ℕ} {ξ : ℕ → Space → ℝ} {y : Space}

/-- The mean of the first m shells. -/
def mean_shell (m : ℕ) (ξ : ℕ → Space → ℝ) (y : Space) : ℝ := (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, ξ i y

structure Nested (U : Space → ℝ) (C ε : ℝ) (m : ℕ) (ξ : ℕ → Space → ℝ) : Prop where
  core : Core U
  size : 1 ≤ m
  one : 1 ≤ C
  ring : ∀ n, Ring U C ε (ξ n)
  finer : ∀ i j, i < j → Finer U (m:ℝ)⁻¹ (ξ i) (ξ j)

namespace Nested

theorem pos (h : Nested U C ε m ξ) : (0:ℝ) < m := Nat.cast_pos.mpr h.size

theorem window (h : Nested U C ε m ξ) : Window (mean_shell m ξ) ε := by
  refine ⟨?_,fun x => mul_nonneg (inv_nonneg.mpr h.pos.le) (Finset.sum_nonneg fun i _ => (h.ring i).window.nonneg x),
    fun x hx => ?_⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => (h.ring i).window.continuous)
  · rw [mean_shell,Finset.sum_eq_zero fun i _ => (h.ring i).window.outside x hx,mul_zero]

theorem pot_mark (h : Nested U C ε m ξ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (x : Space) :
    pot U (fun y => mean_shell m ξ y * g y) x =
      (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, pot U (fun y => ξ i y * g y) x := by
  have hw (i : ℕ) : Window (fun y => ξ i y * g y) ε :=
    ⟨(h.ring i).window.continuous.mul hg,fun y => mul_nonneg ((h.ring i).window.nonneg y) (hn y),
      fun y hy => by rw [(h.ring i).window.outside y hy,zero_mul]⟩
  simp only [pot]
  rw [← integral_finsetSum _ fun i _ => h.core.integrand (hw i) x,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mean_shell]
  rw [← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem pot_plain (h : Nested U C ε m ξ) (x : Space) :
    pot U (mean_shell m ξ) x = (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, pot U (ξ i) x := by
  simpa only [mul_one] using h.pot_mark (g := fun _ => 1) continuous_const (fun _ => zero_le_one) x

theorem upper (h : Nested U C ε m ξ) (i : ℕ) (hy : ξ j y ≠ 0) :
    pot U (ξ i) y ≤ (if i < j then 1 else 0) + (if i = j then C else 0) + (m:ℝ)⁻¹ := by
  have hm := inv_pos.mpr h.pos
  rcases lt_trichotomy i j with hh | rfl | hh
  · rw [ite_eq_left hh,ite_eq_right hh.ne]
    linarith [(abs_le.mp ((h.finer i j hh).1 y hy)).2]
  · rw [ite_eq_right (lt_irrefl i),ite_eq_left rfl]
    linarith [(h.ring i).cap y]
  · rw [ite_eq_right hh.not_gt,ite_eq_right hh.ne']
    linarith [(h.finer j i hh).2 y hy]

theorem lower (h : Nested U C ε m ξ) (i : ℕ) (hy : ξ j y ≠ 0) :
    (if i < j then 1 else 0) - (m:ℝ)⁻¹ ≤ pot U (ξ i) y := by
  split
  · rename_i hh
    linarith [(abs_le.mp ((h.finer i j hh).1 y hy)).1]
  · linarith [h.core.pot_nonneg (h.ring i).window.nonneg y,inv_pos.mpr h.pos]

theorem count (hj : j < m) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range m, (if i < j then a i else 0) = ∑ i ∈ Finset.range j, a i := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem first (h : Nested U C ε m ξ) (hj : j < m) (hy : ξ j y ≠ 0) :
    ((j:ℝ)-1)/m ≤ pot U (mean_shell m ξ) y ∧ pot U (mean_shell m ξ) y ≤ ((j:ℝ)+C+1)/m := by
  have hm := h.pos
  rw [h.pot_plain,inv_mul_eq_div]
  have hs : ∑ i ∈ Finset.range m, (if i < j then (1:ℝ) else 0) = j := by
    rw [count hj fun _ => 1]
    simp
  have hc : ∑ _i ∈ Finset.range m, (m:ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel₀ hm.ne']
  have he : ∑ i ∈ Finset.range m, (if i = j then C else 0) = C := by
    rw [Finset.sum_ite_eq' _ j fun _ => C,ite_eq_left (Finset.mem_range.mpr hj)]
  constructor <;> refine div_le_div_of_nonneg_right ?_ hm.le
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => h.lower i hy
    rw [Finset.sum_sub_distrib,hs,hc] at this
    exact this
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) => h.upper i hy
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs,hc,he] at this
    exact this

end Nested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

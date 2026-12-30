module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All but finitely many central radii meet a given circle
transversely. At such a radius the two normalized distance
coordinates yield a linear inverse bound at both crossings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

open Set Metric
open scoped Topology ComplexConjugate

variable {N S T : Set ℂ} {p q c x y z u v : ℂ} {r s t d ρ ε C : ℝ}

def bad (c p : ℂ) (r : ℝ) : Finset ℝ :=
  {r,dist p c+r,dist p c-r,r-dist p c,-r-dist p c}

theorem avoid_center (h : ρ ∉ bad c p r)
    (hz : dist z p = r) (he : dist z c = ρ) : p ≠ c := by
  rintro rfl
  apply h
  rw [← he,hz]
  exact Finset.mem_insert_self ..

theorem transverse (h : ρ ∉ bad c p r)
    (hz : dist z p = r) (he : dist z c = ρ) : (align c p z).im ≠ 0 := by
  intro hin
  have hs : (align c p z).re^2 = (ρ * dist p c)^2 := by
    rw [← he,← align_norm,Complex.sq_norm,Complex.normSq_apply,hin]
    ring
  have hr := align_re c p z
  rw [hz,he] at hr
  simp only [bad,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with ht|ht
  · have hh : (ρ-dist p c)^2 = r^2 := by linarith only [hr,ht]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ha|ha
    · exact h.2.1 (by linarith only [ha])
    exact h.2.2.1 (by linarith only [ha])
  have hh : (ρ+dist p c)^2 = r^2 := by linarith only [hr,ht]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with ha|ha
  · exact h.2.2.2.1 (by linarith only [ha])
  exact h.2.2.2.2 (by linarith only [ha])

theorem reflected (h : p ≠ c) (he : dist z c = ρ) :
    dist (back c p (conj (align c p z))) c = ρ := by
  apply mul_right_cancel₀ (dist_pos.mpr h).ne'
  rw [← align_norm,align_back h,Complex.norm_conj,align_norm,he]

def rate (c p z : ℂ) (ρ : ℝ) :=
  slope (dist p c) ((ρ+1)*dist p c) (align c p z).im * (2*ρ+1) / dist p c

theorem rate_pos (h : p ≠ c) (hr : 0 < ρ) (z : ℂ) : 0 < rate c p z ρ :=
  div_pos (mul_pos (slope_pos _ _ (by positivity)) (by positivity)) (dist_pos.mpr h)

theorem circle_bound (h : ρ ∉ bad c p r) (hr : 0 < ρ)
    (hz : dist z p = r) (he : dist z c = ρ)
    (hx : dist x p = r) (hd : |dist x c - ρ| < 1) :
    ∃ y : ℂ, (y = z ∨ y = back c p (conj (align c p z))) ∧
      dist x y ≤ rate c p z ρ * |dist x c - ρ| := by
  have hp := avoid_center h hz he
  have hh : dist x c ≤ ρ+1 := by linarith only [(abs_lt.mp hd).2]
  have hn : ‖align c p x‖^2 - ‖align c p z‖^2 =
      dist p c ^ 2 * (dist x c ^ 2-ρ^2) := by
    rw [align_norm,align_norm,he]
    ring
  have hm : 2*((align c p x).re-(align c p z).re) = dist x c ^ 2-ρ^2 := by
    have h₁ := align_re c p x
    have h₂ := align_re c p z
    rw [hx] at h₁
    rw [hz,he] at h₂
    linarith only [h₁,h₂]
  obtain ⟨w,hw,ht⟩ := inverse_bound (K := (ρ+1)*dist p c) (transverse h hz he) hm hn
    (by rw [align_norm]; exact mul_le_mul_of_nonneg_right hh dist_nonneg)
    (by
      rw [align_norm,he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) dist_nonneg)
  refine ⟨back c p w,?_,?_⟩
  · rcases hw with h₁|h₁
    · exact .inl (by rw [h₁,back_align hp])
    exact .inr (congrArg _ h₁)
  rw [rate,div_mul_eq_mul_div]
  apply (le_div_iff₀ (dist_pos.mpr hp)).mpr
  rw [← align_dist,align_back hp]
  refine ht.trans ?_
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg hr.le),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [hh]) (abs_nonneg _)) (slope_pos _ _ (by positivity)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transverse

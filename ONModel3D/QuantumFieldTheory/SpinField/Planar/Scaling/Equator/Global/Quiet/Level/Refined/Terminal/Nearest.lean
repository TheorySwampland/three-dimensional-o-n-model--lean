module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Frontier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Gap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An interior nearest center puts the new material in a strip of width proportional to the arc length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Filter Metric Real
open Physical (arc thickness)
open UniqueCFT.Entropy.Sweep
open ArcLoop (projection distance_sq)
open scoped Classical Topology

variable {z w : ℂ} {s t h κ r : ℝ}

def ends (κ h : ℝ) := arc 0 0 κ ∪ arc h h κ

theorem disk (κ s : ℝ) : arc s s κ = ball (ArcLoop.orbit 1 s) (thickness κ) := by
  ext z
  simp [Physical.arc,ArcLoop.mem,mem_ball]

theorem first (κ : ℝ) : arc 0 0 κ = ball (1:ℂ) (thickness κ) := by
  simp [disk,ArcLoop.orbit]

theorem covers (hh : 0 ≤ h) (κ : ℝ) : ends κ h ⊆ arc 0 h κ := by
  rw [ends,disk,disk]
  rintro z (hz|hz)
  · exact ArcLoop.mem.mpr ⟨0,left_mem_Icc.mpr hh,mem_ball.mp hz⟩
  exact ArcLoop.mem.mpr ⟨h,right_mem_Icc.mpr hh,mem_ball.mp hz⟩

theorem outside (hz : z ∉ ends κ h) :
    thickness κ ≤ dist z 1 ∧ thickness κ ≤ dist z (ArcLoop.orbit 1 h) := by
  rw [ends,first,disk] at hz
  exact ⟨le_of_not_gt fun ht => hz (.inl (mem_ball.mpr ht)),
    le_of_not_gt fun ht => hz (.inr (mem_ball.mpr ht))⟩

/-- At every new point the closest center is interior to the arc. -/
theorem nearest (hz : z ∈ arc 0 h κ) (he : z ∉ ends κ h) :
    ∃ s ∈ Ioo 0 h, dist z (ArcLoop.orbit 1 s) < thickness κ ∧
      z.re * -sin s + z.im * cos s = 0 := by
  obtain ⟨t,ht,hd⟩ := ArcLoop.mem.mp hz
  have hc : Continuous (ArcLoop.orbit 1) :=
    continuous_const.mul (continuous_subtypeVal.comp Circle.exp.continuous)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩
    (f := fun a => dist z (ArcLoop.orbit 1 a)) (continuous_const.dist hc).continuousOn
  have hu := (hmin ht).trans_lt hd
  have hi : s ∈ Ioo 0 h := by
    refine ⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩
    · rintro rfl
      exact he (.inl (ArcLoop.mem.mpr ⟨0,⟨le_rfl,le_rfl⟩,hu⟩))
    rintro rfl
    exact he (.inr (ArcLoop.mem.mpr ⟨s,⟨le_rfl,le_rfl⟩,hu⟩))
  have hp : IsLocalMax (projection z) s := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with t ht
    have ha := pow_le_pow_left₀ dist_nonneg (hmin (Ioo_subset_Icc_self ht)) 2
    dsimp only at ha
    rw [distance_sq,distance_sq] at ha
    linarith only [ha]
  exact ⟨s,hi,hu,hp.hasDerivAt_eq_zero
    (((hasDerivAt_cos s).const_mul z.re).add ((hasDerivAt_sin s).const_mul z.im))⟩

theorem transverse (hk : κ ∈ Ioo (1:ℝ) 2)
    (hz : z ∈ arc 0 h κ) (he : z ∉ ends κ h) :
    |z.im| ≤ 2*h := by
  obtain ⟨s,hs,_,hd⟩ := nearest hz he
  have hh : (projection z s)^2 = ‖z‖^2 := by
    rw [projection,Complex.sq_norm,Complex.normSq_apply]
    linear_combination (z.re^2+z.im^2) * sin_sq_add_cos_sq s -
      (z.re * -sin s + z.im * cos s) * hd
  have hy : z.im = projection z s * sin s := by
    rw [projection]
    linear_combination -z.im * sin_sq_add_cos_sq s + cos s * hd
  have h₁ := (Price.Arc.radial_bounds zero_lt_one hz).2
  have h₂ := (Strong.thickness_bounds hk).2
  rw [hy,abs_mul,←Real.sqrt_sq_eq_abs,hh,Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul (by linarith only [h₁,h₂])
    (abs_sin_le_abs.trans ((abs_of_pos hs.1).trans_le hs.2.le)) (abs_nonneg _) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

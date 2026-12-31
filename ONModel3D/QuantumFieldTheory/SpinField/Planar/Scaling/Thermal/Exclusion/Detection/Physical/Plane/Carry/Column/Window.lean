module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One gradient budget for all dilation radii of the physical cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Filter QFTInfra.Foundation QFTInfra.CFT
open Wall.Separation.Patch.Analytic.Parallel.Experiment (Annular coeff)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open Equator.Rigid.Special.Radial.Forecast.Experiment (enlarge_bound)
open scoped ContDiff Topology

theorem annular_enlarge :
    ∃ L > (0:ℝ), ∀ s > (0:ℝ), Annular s L (enlarge (s/4)) := by
  have hs : ContDiff ℝ ∞ ⇑disc := disc.contDiff
  obtain ⟨B,hB⟩ := disc.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  have hb (x : Point 2) (j : Fin 3) : |fderiv ℝ disc x (axis j)| ≤ |B| := by
    by_cases hx : x ∈ tsupport ⇑disc
    · have hh := (fderiv ℝ disc x).le_opNorm (axis j)
      rw [Real.norm_eq_abs,axis,Pi.norm_single,norm_one,mul_one] at hh
      exact hh.trans ((hB x hx).trans (le_abs_self _))
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  refine ⟨4*|B|+1,by positivity,fun s hs => ?_⟩
  have hd : 0 < s/4 := by positivity
  refine ⟨⟨enlarge_smooth _,enlarge_one hd (by simpa using hd),fun y hy => ?_⟩,?_,?_⟩
  · linarith only [enlarge_bound hd hy]
  · intro j y hy
    have hh : y ∈ tsupport (fderiv ℝ (enlarge (s/4))) := by
      apply subset_tsupport
      intro he
      exact hy (by rw [coeff,he]; rfl)
    linarith only [enlarge_slope hd hh,hs]
  · intro j y
    let x := (s/4)⁻¹ • y
    have he := enlarge_gradient hd x j
    rw [show (s/4) • x = y from smul_inv_smul₀ hd.ne' y] at he
    rw [coeff,he,abs_mul,abs_of_pos (inv_pos.mpr hd),← mul_assoc]
    rw [show s*(s/4)⁻¹ = 4 by field_simp]
    linarith only [hb x j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end

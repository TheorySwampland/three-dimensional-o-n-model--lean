module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the continuum test obtained from the whole array, at most
one translated probe contributes at each location. This gives both
a common support and a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical StatisticalMechanics Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match.Pack (Probe)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Division (center)
open scoped Classical

variable {ψ f : RealTest} {Q : FieldLaw 2} {M n : ℕ}

def patch (M n : ℕ) (ψ f : RealTest) : RealTest :=
  ∑ i ∈ sites M n f, (f (center n i) / mass ψ) • cell ψ n i

theorem patch_apply (M n : ℕ) (ψ f : RealTest) (x : Point 2) :
    patch M n ψ f x = ∑ i ∈ sites M n f, (f (center n i) / mass ψ)*cell ψ n i x := by
  let l : RealTest →ₗ[ℝ] ℝ := ⟨⟨fun g => g x,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  change l (patch M n ψ f) = _
  rw [patch,map_sum]
  exact sum_congr rfl fun i _ => l.map_smul (f (center n i) / mass ψ) (cell ψ n i)

theorem bound (hf : HasCompactSupport ⇑f) : ∃ C ≥ (0:ℝ), ∀ x, |f x| ≤ C := by
  obtain ⟨B,hB⟩ := hf.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx,abs_zero]
    exact le_max_right _ _
  rw [← Real.norm_eq_abs]
  exact (hB _ (subset_tsupport _ hx)).trans (le_max_left _ _)

theorem patch_outside (h : Probe Q ψ) (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ))
    {x : Point 2} (hx : (M:ℝ)+1 < ‖x‖) : (patch M n ψ f - f) x = 0 := by
  have h₀ : f x = 0 := by
    by_contra h₁
    linarith only [hx,hf _ (subset_tsupport _ h₁)]
  change patch M n ψ f x - f x = 0
  rw [h₀,sub_zero,patch_apply]
  refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
  by_contra hv
  have ha := dist_triangle x (center n i) 0
  rw [dist_zero_right,dist_zero_right] at ha
  have hb := (cell_near h hv).trans_le (inv_le_one_of_one_le₀
    (by exact_mod_cast (show 1 ≤ width n from width_pos _)))
  linarith only [hx,ha,hb,hf _ (selected hi)]

theorem patch_bound (h : Probe Q ψ) (hf : HasCompactSupport ⇑f) :
    ∃ C ≥ (0:ℝ), ∀ M n x, |(patch M n ψ f - f) x| ≤ C := by
  obtain ⟨B,hB,hb⟩ := bound hf
  obtain ⟨D,hD,hd⟩ := bound h.compact
  have hp := mass_pos h
  refine ⟨B/mass ψ*D+B,by positivity,fun M n x => ?_⟩
  refine (abs_sub (patch M n ψ f x) (f x)).trans (add_le_add ?_ (hb _))
  rw [patch_apply]
  by_cases he : ∃ i ∈ sites M n f, cell ψ n i x ≠ 0
  · obtain ⟨i,hi,hx⟩ := he
    rw [sum_eq_single_of_mem i hi,abs_mul,abs_div,abs_of_pos hp,cell_apply]
    · exact mul_le_mul (div_le_div_of_nonneg_right (hb _) hp.le) (hd _) (abs_nonneg _)
        (by positivity)
    exact fun j _ hj => mul_eq_zero_of_right _ (Classical.byContradiction fun hz => hj (unique h hz hx))
  rw [sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (not_not.mp
    (fun hx => he ⟨i,hi,hx⟩))),abs_zero]
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end

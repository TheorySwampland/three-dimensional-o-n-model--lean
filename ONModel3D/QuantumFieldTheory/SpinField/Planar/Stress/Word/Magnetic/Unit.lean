module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-!
# Comparing magnetic normalizations across meshes

A nonzero probe compares units at one spacing. A two-point reading at
the same lattice displacement then compares the regular unit at a
vanishing spacing and a nearby dyadic spacing.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Scaling.Collision Filter MeasureTheory
open QFTInfra.Foundation (Point)
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (point index grid_limit)
open scoped Topology

namespace Magnetic

variable {ν : State} {S : LatticeFamily} {μ ρ : FieldLaw 2} {z w : UnitFn}
    {a : ℕ → Spacing} {v : ℕ → ℕ} {r δ : ℝ}

private theorem probe_factor (hS : IsRawField S)
    (h : HasFieldLimit atBot (law ν S z) μ) (ha : Vanishing a) :
    Tendsto (fun k => (z (a k)).val * probeNorm ν S plateau (a k)) atTop
      (𝓝 (Real.sqrt (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure))) := by
  have ht := NonGaussian.Ratio.tendsto_atBot_of_vanishing ha
  exact tendsto_probe_factor hS (a := a) (z := z)
    ⟨h.1.comp ht, fun n f => ⟨(h.2 n f).1, fun k => (h.2 n f).2.1 (a k), (h.2 n f).2.2.comp ht⟩⟩
    plateau

/-- The input normalization itself need not be a continuous function of the spacing. -/
theorem ratio_same_mesh (hS : IsRawField S) (h : HasFieldLimit atBot (law ν S z) μ)
    (hw : Input ν S w ρ δ) (ha : Vanishing a) :
    ∃ s : ℝ, Tendsto (fun k => (z (a k)).val / (w (a k)).val) atTop (𝓝 s) := by
  have hz := probe_factor hS h ha
  have ht := probe_factor hS hw.limit ha
  have hp := Real.sqrt_pos.mpr (hw.nondegenerate.2 0 plateau plateau_ne_zero)
  refine ⟨_, (hz.div ht hp.ne').congr' ?_⟩
  filter_upwards [ht.eventually_ne hp.ne'] with k hk
  exact mul_div_mul_right _ _ (mul_ne_zero_iff.mp hk).2

/-- An identical raw spin product in the two grids cancels in the ratio. -/
theorem ratio_regular_to_dyadic (hg : GridLimit ν w (powerKernel δ))
    (ha : Vanishing a) (hv : Tendsto v atTop atTop) (hr : 0 < r)
    (ht : Tendsto (fun k => (mesh (v k)).val / (a k).val) atTop (𝓝 r)) :
    ∃ s : ℝ, Tendsto (fun k => (w (a k)).val / (w (mesh (v k))).val) atTop (𝓝 s) := by
  let y : Point 2 := Pi.single 0 1
  have hy : y ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    simp [y] at h₀
  have hp : 0 < powerKernel δ y 0 := by
    norm_num [powerKernel, radius, y, Fin.sum_univ_three, Pi.single_apply]
  let u := fun k => index (v k) y
  have hu : Tendsto (fun k => position (mesh (v k)) (u k)) atTop (𝓝 y) :=
    grid_limit hv tendsto_const_nhds
  have hu' : Tendsto (fun k => position (a k) (u k)) atTop (𝓝 (r⁻¹ • y)) := by
    refine ((ht.inv₀ hr.ne').smul hu).congr fun k => ?_
    rw [inv_div, ← position_change]
  have hz (b : ℕ → Spacing) : Tendsto (fun k => position (b k) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k => by funext i; simp [position]
  have hb := NonGaussian.Harmonic.Magnetic.vanishing hv
  have h₁ := hg _ _ (smul_ne_zero (inv_ne_zero hr.ne') hy) a ha u (fun _ => 0) hu' (hz a)
  have h₂ := hg _ _ hy _ hb u (fun _ => 0) hu (hz _)
  refine ⟨_, (h₁.div h₂ hp.ne').sqrt.congr' ?_⟩
  filter_upwards [h₂.eventually_ne hp.ne'] with k hk
  have hp' := (mul_ne_zero_iff.mp hk).2
  simp only [Pi.div_apply, Function.comp_apply, mul_div_mul_right _ _ hp', ← div_pow]
  exact Real.sqrt_sq (div_pos (w (a k)).property (w (mesh (v k))).property).le

/-- Combining the two comparisons yields a finite scalar on the chosen subsequence. -/
theorem ratio_to_dyadic (hS : IsRawField S) (h : HasFieldLimit atBot (law ν S z) μ)
    (hw : Input ν S w ρ δ) (hg : GridLimit ν w (powerKernel δ))
    (ha : Vanishing a) (hv : Tendsto v atTop atTop) (hr : 0 < r)
    (ht : Tendsto (fun k => (mesh (v k)).val / (a k).val) atTop (𝓝 r)) :
    ∃ s : ℝ, Tendsto (fun k => (z (a k)).val / (w (mesh (v k))).val) atTop (𝓝 s) := by
  obtain ⟨_, h₁⟩ := ratio_same_mesh hS h hw ha
  obtain ⟨_, h₂⟩ := ratio_regular_to_dyadic hg ha hv hr ht
  exact ⟨_, (h₁.mul h₂).congr fun k => div_mul_div_cancel₀ (w (a k)).property.ne'⟩

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

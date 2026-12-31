module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Approach
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Ring

/-! Test a candidate derivative against moving secants. The
direction parameters stay on the unit sphere. No estimate at
the zero step of the approximating maps is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {u : Ultrafilter ℕ} {f : ℕ → X → ℝ} {g : X → ℝ} {D : X →L[ℝ] ℝ}

theorem frechet (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ x, Tendsto (fun i => f i x) u (𝓝 (g x)))
    (hh : ∀ s : ℕ → X, ∀ x, Tendsto s u (𝓝 x) → (∀ᶠ i in u, ‖s i‖ = 1) →
      ∀ t : ℕ → ℝ, Tendsto t u (𝓝 0) → (∀ᶠ i in u, t i ≠ 0) →
        Tendsto (fun i => (f i (t i • s i) - f i 0)/t i) u (𝓝 (D x))) :
    HasFDerivAt g D 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero]
  rw [← nhdsWithin_univ (a := (0:X))]
  refine approach hu (f := fun i r => ‖r‖⁻¹ * ‖f i r - f i 0 - D r‖) ?_ ?_
  · intro r _
    exact (((hf r).sub (hf 0)).sub_const _).norm.const_mul _
  intro r hr
  by_cases hz : ∀ᶠ i in u, r i = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with i hi
    simp [hi]
  have hn := Ultrafilter.eventually_not.mpr hz
  let s i := ‖r i‖⁻¹ • r i
  have hs : ∀ᶠ i in u, ‖s i‖ = 1 := by
    filter_upwards [hn] with i hi
    simp [s,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
  have hm : Metric.sphere 0 1 ∈ u.map s := by
    change ∀ᶠ i in u, s i ∈ Metric.sphere 0 1
    simpa only [Metric.mem_sphere,dist_zero_right] using hs
  obtain ⟨x,_,hx⟩ := (isCompact_sphere (0:X) 1).ultrafilter_le_nhds' (u.map s) hm
  have hl : Tendsto s u (𝓝 x) := hx
  have ht := (hr.mono_right nhdsWithin_le_nhds).norm
  rw [norm_zero] at ht
  have hd := ((hh s x hl hs _ ht (hn.mono fun _ hi => norm_ne_zero_iff.mpr hi)).sub
    ((D.continuous.tendsto x).comp hl)).norm
  rw [sub_self,norm_zero] at hd
  refine hd.congr' ?_
  filter_upwards [hn] with i hi
  have he := norm_ne_zero_iff.mpr hi
  simp only [s,smul_inv_smul₀ he,Function.comp_apply,map_smul,smul_eq_mul,
    div_eq_inv_mul,← mul_sub,norm_mul,Real.norm_eq_abs,abs_inv,abs_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end

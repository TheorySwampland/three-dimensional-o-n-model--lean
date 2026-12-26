module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Rotation

/-! The stage costs at most the transverse Jacobian. The sign and the two surrounding rotations preserve the spherical prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

variable (hd : Distinct a b c d)

theorem measurable_bump (δ : ℝ) (neg : Bool) : Measurable (bump hd δ neg) := by
  unfold bump
  split
  · exact (plane_preserving _ _ _).measurable.comp (Raise.measurable_stage _ _)
  exact measurable_id

theorem measurable_undo (θ δ : ℝ) (neg : Bool) : Measurable (undo hd θ δ neg) :=
  (measurable_rotate hd (-θ)).comp ((measurable_bump hd δ neg).comp (measurable_rotate hd θ))

variable (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
include hδ hδ'

theorem lintegral_bump (neg : Bool) {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (bump hd δ neg q) ∂sphereLaw N) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N:ℕ)) * ∫⁻ q, f q ∂sphereLaw N := by
  have h := plane_preserving a b (if neg then π else 0)
  simp_rw [bump_eq hd hδ hδ']
  exact (Raise.lintegral_stage hd.ab (contract_mem hδ hδ') (hf.comp h.measurable)).trans_eq
    (congrArg (_ * ·) (h.lintegral_comp hf))

theorem map_bump_le (neg : Bool) :
    (sphereLaw N).map (bump hd δ neg) ≤ ENNReal.ofReal ((2 : ℝ) ^ (N:ℕ)) • sphereLaw N := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map (measurable_one.indicator hS) (measurable_bump hd δ neg)]
  exact lintegral_bump hd hδ hδ' neg (measurable_one.indicator hS)

theorem lintegral_undo (θ : ℝ) (neg : Bool) {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f (undo hd θ δ neg q) ∂sphereLaw N) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (N:ℕ)) * ∫⁻ q, f q ∂sphereLaw N := by
  have hm := hf.comp (measurable_rotate hd (-θ))
  have he := (rotate_preserving hd θ).lintegral_comp (hm.comp (measurable_bump hd δ neg))
  exact he.trans_le ((lintegral_bump hd hδ hδ' neg hm).trans_eq
    (congrArg (_ * ·) ((rotate_preserving hd (-θ)).lintegral_comp hf)))

theorem map_undo_le (θ : ℝ) (neg : Bool) :
    (sphereLaw N).map (undo hd θ δ neg) ≤ ENNReal.ofReal ((2 : ℝ) ^ (N:ℕ)) • sphereLaw N := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hS, ← lintegral_indicator_one hS,
    lintegral_map (measurable_one.indicator hS) (measurable_undo hd θ δ neg)]
  exact lintegral_undo hd hδ hδ' θ neg (measurable_one.indicator hS)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end

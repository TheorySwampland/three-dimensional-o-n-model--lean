module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Linear
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Pointwise interval bounds are preserved by a suitable representative of a
magnetic scalar limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar

open Critical Filter MeasureTheory Set
open Plane.Bridge (Config)
open Recovery.Separation.Transfer (product_bound)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : Measure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ}

def clamp (a b x : ℝ) : ℝ := max a (min b x)

theorem clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clamp_eq {a b x : ℝ} (h : x ∈ Icc a b) : clamp a b x = x := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

theorem clamp_lipschitz (a b : ℝ) : LipschitzWith 1 (clamp a b) :=
  (LipschitzWith.id.const_min b).const_max a

theorem abs_sub_clamp_le {a b x : ℝ} (h : x ∈ Icc a b) (y : ℝ) :
    |x - clamp a b y| ≤ |x - y| := by
  have h' := (clamp_lipschitz a b).dist_le_mul x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul,clamp_eq h] using h'

omit [IsProbabilityMeasure ρ] in
theorem of_limit (hg : MeasurePreserving g ρ μ.toMeasure) {u : Field 2 → ℝ}
    (hu : MemLp u 2 μ.toMeasure)
    (h : Tendsto (fun p => ∫ ξ, (f p (π (j p) ξ) - u (g ξ))^2 ∂ρ) V (𝓝 0)) :
    Scalar ρ μ π g j V f := by
  refine ⟨hu.toLp u,h.congr fun p => integral_congr_ae ?_⟩
  filter_upwards [hg.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp] with ξ hξ
  change (hu.toLp u) (g ξ) = u (g ξ) at hξ
  exact congrArg (fun c => (f p (π (j p) ξ) - c)^2) hξ.symm

omit [IsProbabilityMeasure ρ] in
theorem bounded_limit (h : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 ν)
    {a b : ℝ} (hab : a ≤ b) (hB : ∀ p σ, f p σ ∈ Icc a b) :
    ∃ u : Field 2 → ℝ, Measurable u ∧ MemLp u 2 μ.toMeasure ∧
      (∀ ω, u ω ∈ Icc a b) ∧
      Tendsto (fun p => ∫ ξ, (f p (π (j p) ξ) - u (g ξ))^2 ∂ρ) V (𝓝 0) := by
  obtain ⟨x,hx⟩ := h
  let u := clamp a b ∘ x
  have hu : Measurable u := (clamp_lipschitz a b).continuous.measurable.comp
    (Lp.stronglyMeasurable x).measurable
  have hU (ω : Field 2) : u ω ∈ Icc a b := clamp_mem hab _
  have hui : MemLp u 2 μ.toMeasure := MemLp.of_bound hu.aestronglyMeasurable (max |a| |b|)
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans
        ((neg_abs_le a).trans (hU ω).1),(hU ω).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩)
  refine ⟨u,hu,hui,hU,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun p => ?_) hx⟩
  have hp := (hm p).comp_measurePreserving (hπ (j p))
  refine integral_mono (hp.sub (hui.comp_measurePreserving hg)).integrable_sq
    (hp.sub ((Lp.memLp x).comp_measurePreserving hg)).integrable_sq fun ξ => ?_
  exact sq_le_sq.mpr (abs_sub_clamp_le (hB p (π (j p) ξ)) (x (g ξ)))

theorem mean_abs_tendsto (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 ν)
    {u : Field 2 → ℝ} (hu : MemLp u 2 μ.toMeasure)
    (h : Tendsto (fun p => ∫ ξ, (f p (π (j p) ξ) - u (g ξ))^2 ∂ρ) V (𝓝 0)) :
    Tendsto (fun p => ∫ ξ, |f p (π (j p) ξ) - u (g ξ)| ∂ρ) V (𝓝 0) := by
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun p => ?_)
    (by simpa only [Real.sqrt_zero] using h.sqrt)
  have hp := (hm p).comp_measurePreserving (hπ (j p))
  simpa only [Pi.sub_apply,Function.comp_apply,mul_one,one_pow,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,Real.sqrt_one] using
    product_bound (hp.sub (hu.comp_measurePreserving hg)) (memLp_const (1 : ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar
end

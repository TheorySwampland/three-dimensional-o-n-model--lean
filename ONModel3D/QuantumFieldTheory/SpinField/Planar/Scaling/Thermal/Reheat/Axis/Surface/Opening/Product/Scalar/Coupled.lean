module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Approx
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Approx
import Mathlib.Tactic.Linarith

/-! Approximation by bounded magnetic functions on the coupling implies a single
magnetic scalar limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Transport (embed embedded)
open Equator.Contact.Outer.Multiply.Scalar (dist_sq tendsto_of_approx_closed)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsFiniteMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ}

/-- A common pointwise bound upgrades eventual mean absolute approximation on the coupling
to strong square convergence to one magnetic function. -/
theorem of_coupled_approx
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, Measurable (f p)) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p σ, |f p σ| ≤ C)
    (h : ∀ ε > 0, ∃ F : Field 2 → ℝ, Measurable F ∧ (∀ φ, |F φ| ≤ C) ∧
      ∀ᶠ p in V, (∫ ξ, |f p (π (j p) ξ) - F (g ξ)| ∂ρ) ≤ ε) :
    Scalar ρ μ π g j V f := by
  have hfm (p : ι) : MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure := MemLp.of_bound (hm p).aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hf p σ))
  let q := lift hπ j hfm
  have hclosed : IsClosed (range (embed hg)) :=
    (embed hg).isometry.antilipschitzWith.isClosed_range (embed hg).isometry.uniformContinuous
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ y ∈ range (embed hg), ∀ᶠ p in V, dist (q p) y < ε := by
    have hden : 0 < 2*C+1 := by positivity
    let δ := ε^2 / (2*C+1)
    have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) hden
    obtain ⟨F,hFm,hF,hClose⟩ := h δ hδ
    have hFi : MemLp F 2 μ.toMeasure := MemLp.of_bound hFm.aestronglyMeasurable C
      (.of_forall fun φ => (Real.norm_eq_abs _).trans_le (hF φ))
    let x := hFi.toLp F
    refine ⟨embed hg x,mem_range_self x,hClose.mono fun p hp => ?_⟩
    have hE := ((hfm p).comp_measurePreserving (hπ (j p))).sub (hFi.comp_measurePreserving hg)
    have hSq (ξ : Ξ) : (f p (π (j p) ξ) - F (g ξ))^2 ≤ (2*C)*|f p (π (j p) ξ) - F (g ξ)| := by
      have hB : |f p (π (j p) ξ) - F (g ξ)| ≤ 2*C := (abs_sub_le _ 0 _).trans (by
        simpa only [sub_zero,zero_sub,abs_neg,two_mul] using add_le_add (hf p _) (hF _))
      rw [← sq_abs (f p (π (j p) ξ) - F (g ξ)),pow_two]
      exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)
    have herr : (∫ ξ, (f p (π (j p) ξ) - F (g ξ))^2 ∂ρ) ≤ (2*C)*δ := by
      have hi := integral_mono hE.integrable_sq ((hE.integrable one_le_two).abs.const_mul (2*C)) hSq
      have hi' : (∫ ξ, (f p (π (j p) ξ) - F (g ξ))^2 ∂ρ) ≤
          (2*C)*(∫ ξ, |f p (π (j p) ξ) - F (g ξ)| ∂ρ) := by
        simpa only [Function.comp_apply,Pi.sub_apply,integral_const_mul] using hi
      exact hi'.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hd := dist_sq (lift_ae hπ j hfm p) (embedded hg hFi.coeFn_toLp)
    change dist (q p) (embed hg x) ^ 2 = ∫ ξ, (f p (π (j p) ξ) - F (g ξ))^2 ∂ρ at hd
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [hd]
    exact herr.trans_lt ((mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hδ).trans_eq
      (mul_div_cancel₀ _ hden.ne'))
  obtain ⟨_,⟨x,rfl⟩,hy⟩ := tendsto_of_approx_closed hclosed hnear
  exact (iff_lift hπ hg hfm).mpr ⟨x,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Arithmetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Approx
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic.Linarith

/-! Uniformly bounded scalar readings can be recovered from mean absolute approximations
by magnetic scalars. The approximants are clipped to the bounds of the target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Transport (embed)
open Equator.Contact.Outer.Multiply.Scalar (clamp clamp_lipschitz abs_sub_clamp_le dist_sq of_limit abs_clamp_le tendsto_of_approx_closed)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ}

theorem clipped (hf : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) {C : ℝ} (hC : 0 ≤ C) :
    Scalar ρ μ π g j V (fun p σ => clamp (-C) C (f p σ)) := by
  obtain ⟨x,hx⟩ := hf
  let T := clamp (-C) C
  have hmT : Measurable T := (clamp_lipschitz _ _).continuous.measurable
  have hi : MemLp (T ∘ x) 2 μ.toMeasure := MemLp.of_bound
    (hmT.comp (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable C (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_clamp_le hC (x ω))
  apply of_limit hg hi
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun p => ?_) hx
  have hp := (hm p).comp_measurePreserving (hπ (j p))
  have him : MemLp (fun ξ => T (f p (π (j p) ξ))) 2 ρ :=
    MemLp.of_bound (hmT.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable C
      (.of_forall fun ξ => by
        rw [Real.norm_eq_abs]
        exact abs_clamp_le hC _)
  refine integral_mono (him.sub (hi.comp_measurePreserving hg)).integrable_sq
    (hp.sub ((Lp.memLp x).comp_measurePreserving hg)).integrable_sq fun ξ => sq_le_sq.mpr ?_
  simpa only [T,Function.comp_apply,Pi.sub_apply,Real.dist_eq,NNReal.coe_one,one_mul] using
    (clamp_lipschitz (-C) C).dist_le_mul (f p (π (j p) ξ)) (x (g ξ))

set_option maxHeartbeats 1200000 in
private theorem near_of_approx
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hfm : ∀ p, MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p σ, |f p σ| ≤ C)
    (h : ∀ ε > 0, ∃ F : ι → Config → ℝ, Scalar ρ μ π g j V F ∧
      (∀ p, MemLp (F p) 2 (XY.freeState (β (j p))).toMeasure) ∧ ∀ᶠ p in V, (∫ σ, |f p σ - F p σ| ∂(XY.freeState (β (j p))).toMeasure) ≤ ε) :
    ∀ ε > 0, ∃ x : Lp ℝ 2 μ.toMeasure,
      ∀ᶠ p in V, dist (lift hπ j hfm p) (embed hg x) < ε := by
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have hden : 0 < 2*C+1 := by positivity
  let δ := d^2 / (2*C+1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hd) hden
  obtain ⟨F,hF,hFm,hClose⟩ := h δ hδ
  let F₀ (p : ι) (σ : Config) := clamp (-C) C (F p σ)
  have hF₀m (p : ι) : MemLp (F₀ p) 2 (XY.freeState (β (j p))).toMeasure :=
    MemLp.of_bound ((clamp_lipschitz (-C) C).continuous.measurable.comp_aemeasurable
      (hFm p).aemeasurable).aestronglyMeasurable C (.of_forall fun σ => by
        rw [Real.norm_eq_abs]
        exact abs_clamp_le hC (F p σ))
  let Q := lift hπ j hF₀m
  obtain ⟨x,hx⟩ := (iff_lift hπ hg hF₀m).mp (clipped hF hπ hg hFm hC)
  refine ⟨x,?_⟩
  filter_upwards [hClose,Metric.tendsto_nhds.mp hx d hd] with p hp hxp
  have hjp : (∫ σ, |f p σ - F₀ p σ| ∂(XY.freeState (β (j p))).toMeasure) ≤ δ :=
    (integral_mono (((hfm p).sub (hF₀m p)).integrable one_le_two).abs
      (((hfm p).sub (hFm p)).integrable one_le_two).abs
      fun σ => abs_sub_clamp_le (abs_le.mp (hf p σ)) (F p σ)).trans hp
  have hmDiff := (hfm p).sub (hF₀m p)
  have hSq (σ : Config) : (f p σ - F₀ p σ)^2 ≤ (2*C) * |f p σ - F₀ p σ| := by
    have hφ : |f p σ - F₀ p σ| ≤ 2*C := (abs_sub_le (f p σ) 0 (F₀ p σ)).trans (by
      simpa only [sub_zero,zero_sub,abs_neg,two_mul] using
        add_le_add (hf p σ) (abs_clamp_le hC (F p σ)))
    calc
      _ = |f p σ - F₀ p σ| * |f p σ - F₀ p σ| := by
        rw [← sq_abs (f p σ - F₀ p σ),pow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right hφ (abs_nonneg (f p σ - F₀ p σ))
  have he : (∫ σ, (f p σ - F₀ p σ)^2 ∂(XY.freeState (β (j p))).toMeasure) ≤ (2*C)*δ := by
    have he := integral_mono hmDiff.integrable_sq
      ((hmDiff.integrable one_le_two).abs.const_mul (2*C)) hSq
    have he' : (∫ σ, (f p σ - F₀ p σ)^2 ∂(XY.freeState (β (j p))).toMeasure) ≤ (2*C)*(∫ σ, |f p σ - F₀ p σ| ∂(XY.freeState (β (j p))).toMeasure) := by
      simpa only [Pi.sub_apply,integral_const_mul] using he
    exact he'.trans (mul_le_mul_of_nonneg_left hjp (by positivity))
  have heMap : (∫ ξ, (f p (π (j p) ξ) - F₀ p (π (j p) ξ))^2 ∂ρ) =
      ∫ σ, (f p σ - F₀ p σ)^2 ∂(XY.freeState (β (j p))).toMeasure := by
    have hi := hmDiff.integrable_sq
    rw [← (hπ (j p)).map_eq] at hi ⊢
    exact (integral_map (hπ (j p)).measurable.aemeasurable
      (f := fun σ => (f p σ - F₀ p σ)^2) hi.aestronglyMeasurable).symm
  have hdist : dist (lift hπ j hfm p) (Q p) ≤ d := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hd.le ?_
    rw [dist_sq (lift_ae hπ j hfm p) (lift_ae hπ j hF₀m p)]
    change (∫ ξ, (f p (π (j p) ξ) - F₀ p (π (j p) ξ))^2 ∂ρ) ≤ d^2
    rw [heMap]
    exact he.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ hden.ne'))
  exact (dist_triangle (lift hπ j hfm p) (Q p) (embed hg x)).trans_lt
    ((add_lt_add_of_le_of_lt hdist hxp).trans_eq (add_halves ε))

/-- Mean absolute approximation by magnetic readings is enough for a bounded target.
There is no common bound on the approximating family. -/
theorem of_approx
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, Measurable (f p)) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p σ, |f p σ| ≤ C)
    (h : ∀ ε > 0, ∃ F : ι → Config → ℝ, Scalar ρ μ π g j V F ∧
      (∀ p, MemLp (F p) 2 (XY.freeState (β (j p))).toMeasure) ∧ ∀ᶠ p in V, (∫ σ, |f p σ - F p σ| ∂(XY.freeState (β (j p))).toMeasure) ≤ ε) :
    Scalar ρ μ π g j V f := by
  have hfm (p : ι) : MemLp (f p) 2 (XY.freeState (β (j p))).toMeasure := MemLp.of_bound (hm p).aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hf p σ))
  let q := lift hπ j hfm
  have hclosed : IsClosed (range (embed hg)) := (embed hg).isometry.antilipschitzWith.isClosed_range (embed hg).isometry.uniformContinuous
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ y ∈ range (embed hg), ∀ᶠ p in V, dist (q p) y < ε := by
    obtain ⟨x,hx⟩ := near_of_approx hπ hg hfm hC hf h ε hε
    exact ⟨embed hg x,mem_range_self x,hx⟩
  obtain ⟨_,⟨x,rfl⟩,hy⟩ := tendsto_of_approx_closed hclosed hnear
  exact (iff_lift hπ hg hfm).mpr ⟨x,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar
end

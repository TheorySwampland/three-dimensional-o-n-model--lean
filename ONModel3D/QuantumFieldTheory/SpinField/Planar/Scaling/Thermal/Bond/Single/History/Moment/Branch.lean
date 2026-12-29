module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Power

/-! # A high moment across separated cells

The mixed terms require only one first absolute moment and one
lower moment. Both bounds will be applied after the local projection.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Site} {F : ι → Observable}
variable {C A U V δ : ℝ} {r R b q : ℕ} {X Y : Observable}

omit [Fintype ι] in
theorem cross_bounded (hF : ∀ i, Local r (F i)) (q : ℕ) (i j : ι) :
    IsBoundedObservable (fun ω => cross q (fun k => shift (x k) (F k) ω) i j) := by
  unfold cross
  by_cases h : i = j
  · exact .of_continuous (by simp [h]; exact continuous_const)
  · simp only [ite_eq_right h]
    simpa only [pow_one] using! (Displacement.Odd.bounded_pow
      ((hF i).bounded.translate (x i)) q).mul
        (Displacement.Odd.bounded_pow ((hF j).bounded.translate (x j)) 1)

theorem cross_estimate (h : Costs b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    {u v : Site} (hu : u ∈ box R) (hv : v ∈ box R) (hd : 16*(r:ℝ) < dist u v)
    (hX : Local r X) (hY : Local r Y)
    (hU : normMoment r (q+1) X ≤ U) (hV : normMoment r 1 Y ≤ V)
    (hδ : 0 < δ) :
    (∫ ω, |shift u X ω|^q * |shift v Y ω| ∂(freeCube R).toMeasure) ≤
      C^2 * ((δ*U + (δ⁻¹)^q) * V) := by
  have he := h.two hr hR hu hv hd (hX.magnitude q) hY
  have h₁ := (lower hX q hδ).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hU hδ.le) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ hV (normMoment_nonneg _ _ _) ((normMoment_nonneg _ _ _).trans h₁))
    (sq_nonneg C))
  simpa only [normMoment, magnitude, shift, Function.comp_apply, abs_pow, abs_abs, pow_one] using he

omit [DecidableEq ι] in
theorem branch [Nonempty ι] (h : Costs b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : ∀ i, x i ∈ box R) (hd : Pairwise fun i j => 16*(r:ℝ) < dist (x i) (x j))
    (hF : ∀ i, Local r (F i))
    (hU : ∀ i, normMoment r (q+1) (F i) ≤ U)
    (hV : ∀ i, normMoment r 1 (F i) ≤ V) (hδ : 0 < δ) :
    let N := (Fintype.card ι:ℝ)
    normMoment R (q+1) (total x F) ≤ N * (C * U) +
      (q+1:ℝ) * N^q * (N * (N * (C^2 * ((δ*U + (δ⁻¹)^q) * V)))) := by
  classical
  intro N
  let D (i : ι) (ω : SpinConfiguration 2) := |shift (x i) (F i) ω|^(q+1)
  let W := C^2 * ((δ*U + (δ⁻¹)^q) * V)
  let Q (i j : ι) (ω : SpinConfiguration 2) := cross q (fun k => shift (x k) (F k) ω) i j
  let μ := (freeCube R).toMeasure
  have h₁ (i : ι) (_ : i ∈ Finset.univ) : Integrable (D i) μ :=
    ((hF i).translate (hx i)).int_pow _ _
  have h₂ (i j : ι) (_ : j ∈ Finset.univ) : Integrable (Q i j) μ :=
    (cross_bounded (x := x) hF q i j).integrable _
  have h₃ (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => ∑ j, Q i j ω) μ := integrable_finsetSum _ (h₂ i)
  have hD : (∫ ω, ∑ i, D i ω ∂μ) ≤ N * (C * U) := by
    rw [integral_finsetSum _ h₁]
    have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (h.moment hr hR (hx i) (hF i) (q+1)).trans (mul_le_mul_of_nonneg_left (hU i) h.pos.le)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! he
  have hu : 0 ≤ U := (normMoment_nonneg _ _ _).trans (hU (Classical.arbitrary ι))
  have hv : 0 ≤ V := (normMoment_nonneg _ _ _).trans (hV (Classical.arbitrary ι))
  have hQ (i : ι) : (∫ ω, ∑ j, Q i j ω ∂μ) ≤ N * W := by
    rw [integral_finsetSum _ (h₂ i)]
    have hq (j : ι) (_ : j ∈ Finset.univ) : (∫ ω, Q i j ω ∂μ) ≤ W := by
      by_cases he : i = j
      · simp only [Q, cross, he, ite_true, integral_zero]
        unfold W
        positivity
      · simp only [Q, cross, ite_eq_right he]
        exact cross_estimate h hr hR (hx i) (hx j) (hd he) (hF i) (hF j) (hU i) (hV j) hδ
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hq
  have hQ' : (∫ ω, ∑ i, ∑ j, Q i j ω ∂μ) ≤ N * (N*W) := by
    rw [integral_finsetSum _ h₃]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hQ i
  have hh := (integrable_finsetSum _ h₁).add ((integrable_finsetSum _ h₃).const_mul
    ((q+1:ℝ)*N^q))
  refine le_trans (integral_mono ((total_local hx hF).int_pow R (q+1)) hh ?_) ?_
  · intro ω
    simp only [total, Finset.sum_apply]
    exact expansion q fun i => shift (x i) (F i) ω
  · rw [integral_add' (integrable_finsetSum _ h₁) ((integrable_finsetSum _ h₃).const_mul _),
      integral_const_mul]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hQ' (by unfold N; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end

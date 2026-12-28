module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local

/-!
# Twelfth moment across separated blocks

The two-block comparison treats the mixed powers. Its constant is
independent of the number of translates in the array.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Site} {F : ι → Observable}
    {U V δ : ℝ} {b R : ℕ}

def total (x : ι → Site) (F : ι → Observable) : Observable := ∑ i, shift (x i) (F i)

def mixed (x : ι → Site) (F : ι → Observable) (i j : ι) : Observable :=
  fun ω => crossTerm (fun k => shift (x k) (F k) ω) i j

omit [Fintype ι] in
theorem mixed_bounded (hF : ∀ i, Local r (F i)) (i j : ι) :
    IsBoundedObservable (mixed x F i j) := by
  unfold mixed crossTerm
  by_cases h : i = j
  · exact .of_continuous (by simp [h]; exact continuous_const)
  · simp only [ite_eq_right h]
    simpa only [pow_one] using! (Odd.bounded_pow ((hF i).bounded.translate (x i)) 11).mul
      (Odd.bounded_pow ((hF j).bounded.translate (x j)) 1)

omit [Fintype ι] [DecidableEq ι] in
theorem Costs.mixed_le (h : Costs b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    {u v : Site} (hu : u ∈ box R) (hv : v ∈ box R) (hd : 16*(r:ℝ) < dist u v)
    (hX : Local r X) (hY : Local r Y)
    (hU : normMoment r 12 X ≤ U) (hV : normMoment r 2 Y ≤ V)
    (hδ : 0 < δ) :
    (∫ ω, |shift u X ω|^11 * |shift v Y ω| ∂(freeCube R).toMeasure) ≤
      C^2 * ((δ*U + (δ⁻¹)^11) * (1+V)) := by
  have he := h.two hr hR hu hv hd (hX.magnitude 11) hY
  have h₁ := (normMoment_eleven hX hδ).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hU hδ.le) _)
  have h₂ := (normMoment_first hY).trans (add_le_add_right hV _)
  have h₃ := integral_nonneg (μ := (freeCube r).toMeasure) (fun ω => abs_nonneg (Y ω))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ h₃ ((normMoment_nonneg _ _ _).trans h₁)) (sq_nonneg C))
  simpa only [normMoment, magnitude, shift, Function.comp_apply, abs_pow, abs_abs] using he

omit [DecidableEq ι] in
theorem total_local {R : ℕ} (hx : ∀ i, x i ∈ box R) (hF : ∀ i, Local r (F i)) :
    Local (r+R) (total x F) := Local.sum fun i _ => (hF i).translate (hx i)

omit [DecidableEq ι] in
theorem Costs.twelfth_le [Nonempty ι] (h : Costs b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : ∀ i, x i ∈ box R) (hd : Pairwise fun i j => 16*(r:ℝ) < dist (x i) (x j))
    (hF : ∀ i, Local r (F i))
    (hU : ∀ i, normMoment r 12 (F i) ≤ U) (hV : ∀ i, normMoment r 2 (F i) ≤ V)
    (hδ : 0 < δ) :
    let N := (Fintype.card ι:ℝ)
    normMoment R 12 (total x F) ≤ N * (C * U) +
      12 * N^11 * (N * (N * (C^2 * ((δ*U + (δ⁻¹)^11) * (1+V))))) := by
  classical
  intro N
  let D (i : ι) (ω : SpinConfiguration 2) := |shift (x i) (F i) ω|^12
  let W := C^2 * ((δ*U + (δ⁻¹)^11) * (1+V))
  let Q (i j : ι) := mixed x F i j
  let μ := (freeCube R).toMeasure
  have h₁ (i : ι) (_ : i ∈ Finset.univ) : Integrable (D i) μ :=
    ((hF i).translate (hx i)).int_pow _ _
  have h₂ (i j : ι) (_ : j ∈ Finset.univ) : Integrable (Q i j) μ :=
    (mixed_bounded hF i j).integrable _
  have h₃ (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => ∑ j, Q i j ω) μ := integrable_finsetSum _ (h₂ i)

  have hD : (∫ ω, ∑ i, D i ω ∂μ) ≤ N * (C * U) := by
    rw [integral_finsetSum _ h₁]
    have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (h.moment hr hR (hx i) (hF i) 12).trans (mul_le_mul_of_nonneg_left (hU i) h.pos.le)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! he
  have hu : 0 ≤ U := (normMoment_nonneg _ _ _).trans (hU (Classical.arbitrary ι))
  have hv : 0 ≤ V := (normMoment_nonneg _ _ _).trans (hV (Classical.arbitrary ι))
  have hQ (i : ι) : (∫ ω, ∑ j, Q i j ω ∂μ) ≤ N * W := by
    rw [integral_finsetSum _ (h₂ i)]
    have hq (j : ι) (_ : j ∈ Finset.univ) : (∫ ω, Q i j ω ∂μ) ≤ W := by
      by_cases he : i = j
      · simp only [Q, mixed, crossTerm, he, ite_true, integral_zero]
        unfold W
        positivity
      · simp only [Q, mixed, crossTerm, ite_eq_right he]
        exact h.mixed_le hr hR (hx i) (hx j) (hd he) (hF i) (hF j) (hU i) (hV j) hδ
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum hq
  have hQ' : (∫ ω, ∑ i, ∑ j, Q i j ω ∂μ) ≤ N * (N*W) := by
    rw [integral_finsetSum _ h₃]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hQ i
  have hh := (integrable_finsetSum _ h₁).add ((integrable_finsetSum _ h₃).const_mul (12*N^11))
  refine le_trans (integral_mono ((total_local hx hF).int_pow R 12) hh ?_) ?_
  · intro ω
    simp only [total, Finset.sum_apply]
    exact twelfth fun i => shift (x i) (F i) ω
  · rw [integral_add' (integrable_finsetSum _ h₁) ((integrable_finsetSum _ h₃).const_mul _),
      integral_const_mul]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hQ' (by unfold N; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end

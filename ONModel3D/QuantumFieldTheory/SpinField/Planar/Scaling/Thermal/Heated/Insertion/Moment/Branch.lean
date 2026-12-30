module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Branch

/-! A high moment of a sum over separated cells, in every row. The mixed
terms need one first absolute moment and one lower moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment

open Critical hiding cross
open MeasureTheory Filter
open Stress Stress.Fixed.Construction.Displacement
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.Displacement.Posterior (Local total total_local size size_pos
  normalized reading grow factor factor_pos reach reach_le spending spending_pos power_twice magnitude)
open Bond.Single.History.Moment (cross cross_bounded expansion)
open Detect (Coupling freeCube prediction prediction_wall prediction_smul prediction_nonneg
  prediction_le_integral gibbsAverage gibbsAverage_tower bounded_update)
open Detect.Displacement.Report (wall)
open Detect.Displacement.Posterior (Costs normMoment normMoment_nonneg normMoment_smul power_wall
  Band level level_le wall_linear wall_coeff normalized_grow)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {β : ℝ} {ι : Type} [Fintype ι] {x : ι → Site} {F : ι → Observable}

variable {q r R : ℕ} {X : Observable} {δ : ℝ}

theorem lower (hX : Local r X) (q : ℕ) (hd : 0 < δ) :
    normMoment β r q X ≤ δ * normMoment β r (q+1) X + (δ⁻¹)^q := by
  have hi := ((Detect.Displacement.Posterior.Local.int_pow (β := β) hX r (q+1)).const_mul δ).add (integrable_const ((δ⁻¹)^q))
  have hh (ω) : |X ω|^q ≤ δ * |X ω|^(q+1) + (δ⁻¹)^q := by
    by_cases h : |X ω| ≤ δ⁻¹
    · exact (pow_le_pow_left₀ (abs_nonneg _) h q).trans (le_add_of_nonneg_left (by positivity))
    rw [pow_succ, mul_left_comm]
    exact (le_mul_of_one_le_right (by positivity)
      ((inv_le_iff_one_le_mul₀ hd).mp (le_of_not_ge h) |>.trans_eq
        (mul_comm _ _))).trans (le_add_of_nonneg_right (by positivity))
  refine (integral_mono (Detect.Displacement.Posterior.Local.int_pow (β := β) hX _ _) hi hh).trans_eq ?_
  rw [integral_add' ((Detect.Displacement.Posterior.Local.int_pow (β := β) hX _ _).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  rfl

theorem project (hr : 0 < r) (hX : IsBoundedObservable X) (q : ℕ) :
    normMoment β r (q+1) (wall β r X) ≤ normMoment β r (q+1) X := by
  have h₁ : DependsOn (fun _ : SpinConfiguration 2 => (1:ℝ)) (cubeWall r : Set Site) :=
    fun _ _ _ => rfl
  have hh := power_wall (β := β) (by omega : 2 ≤ 2 * (q+1)) hr hX (.of_continuous continuous_const)
    h₁ (fun _ => zero_le_one)
  simpa only [power_twice, mul_one] using! hh

theorem twelve (hX : Local r X) (hq : 12 ≤ q+1) :
    normMoment β r 12 X ≤ 1 + normMoment β r (q+1) X := by
  have hi := (integrable_const (μ := (freeCube β r).toMeasure) (1:ℝ)).add (Detect.Displacement.Posterior.Local.int_pow (β := β) hX r (q+1))
  refine (integral_mono (Detect.Displacement.Posterior.Local.int_pow (β := β) hX r 12) hi ?_).trans ?_
  · intro ω
    change |X ω|^12 ≤ 1 + |X ω|^(q+1)
    rcases le_total |X ω| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h hq).trans (le_add_of_nonneg_left zero_le_one)
  rw [integral_add' (integrable_const _) (Detect.Displacement.Posterior.Local.int_pow (β := β) hX _ _), integral_const, probReal_univ, one_smul]
  exact le_rfl

variable {C A U V : ℝ} {b : ℕ} {Y : Observable}

theorem cross_estimate [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    {u v : Site} (hu : u ∈ box R) (hv : v ∈ box R) (hd : 16*(r:ℝ) < dist u v)
    (hX : Local r X) (hY : Local r Y)
    (hU : normMoment β r (q+1) X ≤ U) (hV : normMoment β r 1 Y ≤ V)
    (hδ : 0 < δ) :
    (∫ ω, |shift u X ω|^q * |shift v Y ω| ∂(freeCube β R).toMeasure) ≤
      C^2 * ((δ*U + (δ⁻¹)^q) * V) := by
  have he := h.two hr hR hu hv hd (hX.magnitude q) hY
  have h₁ := (lower hX q hδ).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hU hδ.le) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ hV (normMoment_nonneg _ _ _) ((normMoment_nonneg _ _ _).trans h₁))
    (sq_nonneg C))
  simpa only [normMoment, magnitude, shift, Function.comp_apply, abs_pow, abs_abs, pow_one] using he

theorem branch [Coupling β] [Nonempty ι] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : ∀ i, x i ∈ box R) (hd : Pairwise fun i j => 16*(r:ℝ) < dist (x i) (x j))
    (hF : ∀ i, Local r (F i))
    (hU : ∀ i, normMoment β r (q+1) (F i) ≤ U)
    (hV : ∀ i, normMoment β r 1 (F i) ≤ V) (hδ : 0 < δ) :
    let N := (Fintype.card ι:ℝ)
    normMoment β R (q+1) (total x F) ≤ N * (C * U) +
      (q+1:ℝ) * N^q * (N * (N * (C^2 * ((δ*U + (δ⁻¹)^q) * V)))) := by
  classical
  intro N
  let D (i : ι) (ω : SpinConfiguration 2) := |shift (x i) (F i) ω|^(q+1)
  let W := C^2 * ((δ*U + (δ⁻¹)^q) * V)
  let Q (i j : ι) (ω : SpinConfiguration 2) := cross q (fun k => shift (x k) (F k) ω) i j
  let μ := (freeCube β R).toMeasure
  have h₁ (i : ι) (_ : i ∈ Finset.univ) : Integrable (D i) μ :=
    Detect.Displacement.Posterior.Local.int_pow ((hF i).translate (hx i)) _ _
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
  refine le_trans (integral_mono (Detect.Displacement.Posterior.Local.int_pow (total_local hx hF) R (q+1)) hh ?_) ?_
  · intro ω
    simp only [total, Finset.sum_apply]
    exact expansion q fun i => shift (x i) (F i) ω
  · rw [integral_add' (integrable_finsetSum _ h₁) ((integrable_finsetSum _ h₃).const_mul _),
      integral_const_mul]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hQ' (by unfold N; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Moment
end

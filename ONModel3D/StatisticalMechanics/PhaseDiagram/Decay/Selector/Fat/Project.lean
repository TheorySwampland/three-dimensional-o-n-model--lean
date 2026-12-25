module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Reflect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Shine

/-! The magnetic projection bound for every test which is a linear combination of
fat marks. The magnetic square is chosen before the scales and the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b k g₀ : ℕ} {U : Finset Cell} {Q : Square}
  {ι : Type} (T : Soup α H D b)

/-- The multiplier of the chain, before the two outer ordinary labels. -/
def score (S : Finset ι) (c : ι → ℝ) (w : ι → Tag k) : ℝ := ∑ i ∈ S, c i * (w i).score

/-- The quadratic form of a linear combination of tags on the circles. -/
def form (g₀ : ℕ) (U : Finset Cell) (S : Finset ι) (c : ι → ℝ) (w : ι → Tag k) (t : Run) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * shared T g₀ U (w i) (w j) t

theorem projection (hQ : T.fair Q) (hpos : 0 < Q.norm) (hb : b ≤ g₀) (hU : U ⊆ half D b g₀)
    (S : Finset ι) (c : ι → ℝ) (w : ι → Tag k) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, a * (score S c w * (3 * α * (shine g₀ U Q).toReal)) - (a / 2) ^ 2 * Q.norm ≤
      3 / 2 * form T g₀ U S c w t + ε := by
  let A (t : Run) := ∑ i ∈ S, c i * gather T g₀ U (w i) Q t
  let B (t : Run) := ∑ i ∈ S, ∑ j ∈ S, c i * c j * pair T g₀ U (w i) (w j) t
  let Y := form T g₀ U S c w
  have h1 : Tendsto A refineLimit (𝓝 (score S c w * (3 * α * (shine g₀ U Q).toReal))) := by
    rw [score, sum_mul]
    refine tendsto_finsetSum S fun i _ => ?_
    rw [mul_assoc]
    exact (tendsto_gather T hQ hb hU (w i)).const_mul (c i)
  have h2 : Tendsto (fun t => B t - 3 / 2 * Y t) refineLimit (𝓝 0) := by
    have h3 := tendsto_finsetSum S fun i _ => tendsto_finsetSum S fun j _ =>
      (tendsto_pair T hb hU (w i) (w j)).const_mul (c i * c j)
    simp only [mul_zero, sum_const_zero] at h3
    refine h3.congr fun t => ?_
    simp only [B, Y, form, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 := (h1.const_mul a).sub h2
  rw [sub_zero] at h3
  filter_upwards [h3.eventually (le_mem_nhds (sub_lt_self _ hε)),
    tendsto_first.eventually (eventually_ge_atTop g₀),
    tendsto_mesh.eventually (eventually_ge_atTop g₀)] with t ht ht' hg
  have h4 : A t ^ 2 ≤ Q.norm * B t := positive_tags T hQ hb hU S c w t ht' hg
  have h5 : a * A t - (a / 2) ^ 2 * Q.norm ≤ B t := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith [sq_nonneg (A t - a / 2 * Q.norm)]
  change _ ≤ 3 / 2 * Y t + ε
  linarith

/-- The lower estimate on the circles. The real number `α` is the coefficient of the
chain and the square of the reflected pairing is in the normalization of `circle`. -/
theorem score_le (hb : b ≤ g₀) (hU : U ⊆ half D b g₀) (hX : 0 < (core_square g₀ U).toReal)
    (S : Finset ι) (c : ι → ℝ) (w : ι → Tag k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in refineLimit, α ^ 2 * score S c w ^ 2 * (core_square g₀ U).toReal ≤
      form T g₀ U S c w t + ε := by
  let X := (core_square g₀ U).toReal
  let a := α * score S c w
  let C := (3 * size g₀ U + 1 / 4) * a ^ 2
  have hC : 0 ≤ C := by have := size_nonneg g₀ U; unfold C; positivity
  let δ := min X (ε / (C + 1))
  have hδ : 0 < δ := lt_min hX (by positivity)
  have hsmall : C * δ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (show δ ≤ ε / (C + 1) from min_le_right _ _)
    linarith
  obtain ⟨Q, hQ, hs, hn⟩ := T.square g₀ U hU δ hδ
  have hq : 0 < Q.norm := by
    have h1 : δ ≤ (core_square g₀ U).toReal := min_le_left _ _
    linarith [(abs_le.mp hn).1]
  have h1 := core_le_shine hQ hb hU hδ.le hs
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 (sq_nonneg a)
  filter_upwards [projection T hQ hq hb hU S c w a (half_pos hε)] with t ht
  rw [← mul_pow]
  change a ^ 2 * _ ≤ _
  rw [show a * (score S c w * (3 * α * (shine g₀ U Q).toReal)) =
    3 * a ^ 2 * (shine g₀ U Q).toReal by unfold a; ring] at ht
  unfold C at hsmall
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end

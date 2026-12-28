module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Table

/-! The magnetic centers satisfy the same physical range conditions
as the reference centers. The complete corrected lattice residual is
a ratio of four finite sums, on just these two sets of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Contact (tendsto_power restricted)
open Speed (spacing error)
open Observation.Lattice (value)

variable {ξ τ : ℝ}

theorem physical_points (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Separate.Test)
    (hξ : 0 < ξ) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, ∀ x ∈ points ν (spacing t) i,
      let y := jointPoint (spacing t) x
      (∀ j k, j ≠ k → error ξ t ^ τ / 4 < dist (y j) (y k)) ∧
      ∀ j, ‖y j‖ < 3 / error ξ t ^ τ := by
  obtain ⟨K, hK, hj, ha⟩ := Lattice.compact_active i
  have hmem (a : Spacing) (x) (hx : x ∈ points ν a i) : jointPoint a x ∈ K := by
    apply ha a x
    intro j
    left
    intro hz
    apply mem_points.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (show sampleCoeff ν a (i.f j) (x j) = 0
      by rw [sampleCoeff, hz, mul_zero])
  by_cases hn : K.Nonempty
  · have hd : ∀ᶠ t in atTop, ∀ j k, j ≠ k → ∀ y ∈ K,
        error ξ t ^ τ / 4 < dist (y j) (y k) := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
      by_cases he : j = k
      · exact Eventually.of_forall fun _ h => (h he).elim
      have hc : Continuous (fun y : Config 2 i.n => dist (y j) (y k)) :=
        (continuous_apply j).dist (continuous_apply k)
      obtain ⟨y, hy, hm⟩ := hK.exists_isMinOn hn hc.continuousOn
      have hp : 0 < dist (y j) (y k) := dist_pos.mpr (fun h => he (hj y hy h))
      have ht := (tendsto_power hξ hτ).div_const 4
      rw [zero_div] at ht
      filter_upwards [ht.eventually_lt_const hp] with t ht' _ z hz
      exact ht'.trans_le (hm hz)
    have hb : ∀ᶠ t in atTop, ∀ j, ∀ y ∈ K, ‖y j‖ < 3 / error ξ t ^ τ := by
      refine eventually_all.mpr fun j => ?_
      have hc : Continuous (fun y : Config 2 i.n => ‖y j‖) := (continuous_apply j).norm
      obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn hn hc.continuousOn
      have ht := (tendsto_power hξ hτ).mul_const ‖y j‖
      rw [zero_mul] at ht
      filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 3)] with t ht' z hz
      exact (hm hz).trans_lt ((lt_div_iff₀' (Real.rpow_pos_of_pos (Speed.error_pos ξ t) τ)).mpr ht')
    filter_upwards [hd, hb] with t h h' x hx
    exact ⟨fun j k hjk => h j k hjk _ (hmem _ _ hx), fun j => h' j _ (hmem _ _ hx)⟩
  exact Eventually.of_forall fun _ x hx => (hn ⟨_, hmem _ x hx⟩).elim

def score (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing) (p : RealTest)
    (m : ℕ) (i : Separate.Test) : ℝ :=
  let X := points ν a i
  let Y := nodes ν a s p m
  let M := ∑ x ∈ X, weight ν a i.f x * spinMoment ν i.l x
  let N := ∑ x ∈ Y, pairWeight ν a s p m x * spinMoment ν (fun _ => 0) x
  (∑ x ∈ X, weight ν a i.f x * velocity ν i.l x) -
    i.n * M / (2 * N) * ∑ x ∈ Y, pairWeight ν a s p m x * velocity ν (fun _ => 0) x

theorem score_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (p : RealTest) (m : ℕ) (i : Separate.Test) :
    score ν a s p m i = restricted ν a (truncate s p) m i := by
  have hs (H : (Fin i.n → Site) → ℝ) : (∑ x ∈ points ν a i, weight ν a i.f x * H x) =
      ∑' x, weight ν a i.f x * H x :=
    (tsum_eq_sum fun _ hx => by rw [not_not.mp (mt mem_points.mpr hx), zero_mul]).symm
  have hy (H : (Fin 2 → Site) → ℝ) :
      (∑ x ∈ nodes ν a s p m, pairWeight ν a s p m x * H x) =
        Contact.away ν a (truncate s p) m H := by
    cases m with
    | zero =>
      have h₀ (x) : Contact.retained 0 x = 0 := by norm_num [Contact.retained, Contact.cut]
      simp [pairWeight, Contact.away, h₀]
    | succ k =>
      rw [away_sum (Nat.succ_pos k)]
      simp only [pairWeight, mul_assoc]
  simp only [score, restricted, hs, hy]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end

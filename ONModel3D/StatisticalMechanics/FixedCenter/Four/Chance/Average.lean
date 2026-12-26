module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Flip

/-! The sampled sum is unbiased after multiplication by p inverse.
Convexity of the square applies even to a signed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem sum_rows (p : ℝ) (c : Bool) (F : (T → Bool) → T → ℝ) :
    (∑ ω, coin p ω * ∑ i ∈ univ.filter (fun i => ω i = c), F ω i) =
      ∑ i, ∑ ω, coin p ω * (if ω i = c then F ω i else 0) := by
  simp only [sum_filter, mul_sum]
  exact sum_comm

theorem sum_one (p : ℝ) (i : T) (x : ℝ) :
    (∑ ω : T → Bool, coin p ω * (if ω i = true then x else 0)) = p*x := by
  have ht : (∑ ω : T → Bool, coin p ω * (if ω i = true then x else 0)) +
      (∑ ω : T → Bool, coin p ω * (if ω i = false then x else 0)) = x := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ ω : T → Bool, coin p ω * x := by
        refine sum_congr rfl fun ω _ => ?_
        cases ω i <;> simp
      _ = x := by rw [← sum_mul, Variance.sum_coin, one_mul]
  have h := force_eq p i (fun _ => x)
  linarith only [h, congrArg (p * ·) ht]

theorem sample_mean (p : ℝ) (F : T → ℝ) :
    (∑ ω : T → Bool, coin p ω * ∑ i ∈ selected ω, F i) = p * ∑ i, F i := by
  unfold selected
  rw [sum_rows p true (fun _ i => F i), mul_sum]
  exact sum_congr rfl fun i _ => sum_one p i _

theorem square_le (hp : 0 < p) (hp₁ : p ≤ 1/2) (F : T → ℝ) :
    p^2 * (∑ i, F i)^2 ≤ ∑ ω : T → Bool, coin p ω * (∑ i ∈ selected ω, F i)^2 := by
  have hc : ConvexOn ℝ Set.univ (fun z : ℝ => z^2) := even_two.convexOn_pow
  have hj := hc.map_sum_le (p := fun ω : T → Bool => ∑ i ∈ selected ω, F i)
    (fun ω _ => Variance.coin_nonneg hp.le (by linarith : p ≤ 1) ω)
    (Variance.sum_coin p) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, sample_mean p F, mul_pow] using hj

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end

module

public import ONModel3D.StatisticalMechanics.Directional.Response
public import ONModel3D.StatisticalMechanics.Directional.Series
public import ONModel3D.StatisticalMechanics.Directional.Impact

/-! Average over the independent site observations by applying the edge
operators in sequence. The estimate is an L² bound in the one
unintegrated letter. See ising-ii/random.md, lines 53–58 and 110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

variable {A : Type} [Fintype A] {U B : Finset Site} {i j : Site} {n : ℕ}
    (p : Site → A → ℝ) (K : A → A → ℝ) (y : Site)

variable {k : ℝ} (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1) (hk : 0 ≤ k)
    (hK : ∀ i j : Site, (∑ a, p i a * ∑ b, p j b * (K a b)^2) ≤ k^2)

include hp hs hk hK

theorem response_sq (n : ℕ) (hi : i ∈ U) (z : Site → A) :
    (∑ a, p i a * (response p K y n U i z a)^2) ≤ (k^n * count y n U i)^2 := by
  induction n generalizing i U with
  | zero =>
    have he : route K y 0 U i = fun _ => count y 0 U i := rfl
    simp only [response,he,avg_const hs,← Finset.sum_mul,hs,one_mul,pow_zero,le_refl]
  | succ n ih =>
    let b (j : Site) := k * (k^n * count y n (U.erase i) j)
    have h (j : Site) : 0 ≤ k^n * count y n (U.erase i) j :=
      mul_nonneg (pow_nonneg hk _) (count_nonneg _ _ _ _)
    have he : k^(n+1) * count y (n+1) U i = ∑ j ∈ around U i, b j := by
      rw [pow_succ',count_step hi,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [he]
    simp only [response_step p K y hi]
    refine weighted_sum_sq_le (around U i) (p i)
      (fun j a => ∑ t, p j t * K a t * response p K y n (U.erase i) j z t)
      b (hp i) (fun j _ => mul_nonneg hk (h j)) ?_
    intro j hj
    refine (operator_sq_le (p i) (p j) K (response p K y n (U.erase i) j z)
      (hp i) (hp j)).trans ?_
    unfold b
    rw [mul_pow k (k^n * _)]
    exact mul_le_mul (hK i j) (ih (mem_erase_of_around hj))
      (Finset.sum_nonneg fun t _ => mul_nonneg (hp j t) (sq_nonneg _)) (sq_nonneg _)

theorem route_le (n : ℕ) (hi : i ∈ U) (hu : U ⊆ B) (z : Site → A) :
    avg p B z (route K y n U i) ≤ k^n * count y n U i := by
  rw [avg_subset hs hu z (route_depends K y n U i), avg_erase p hi]
  exact weighted_mean_le (p i) (response p K y n U i z) (hp i) (hs i)
    (mul_nonneg (pow_nonneg hk _) (count_nonneg _ _ _ _)) (response_sq p K y hp hs hk hK n hi z)

theorem impact_le (S U : Finset Site) (hi : i ∈ U) (hu : U ⊆ B) (z : Site → A) :
    avg p B z (fun v => impact (fun x y => K (v x) (v y)) S U i) ≤
      ∑ t ∈ S, ∑ n ∈ Finset.range U.card, k^n * count t n U i := by
  refine (avg_sum p B z S (fun t v => ∑ n ∈ Finset.range U.card, route K t n U i v)).trans_le ?_
  refine Finset.sum_le_sum fun t _ => ?_
  rw [avg_sum p B z _ (fun n => route K t n U i)]
  exact Finset.sum_le_sum fun n _ => route_le p K t hp hs hk hK n hi hu z

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end

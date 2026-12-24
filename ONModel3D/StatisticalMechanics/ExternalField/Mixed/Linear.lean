module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! Bounds for covariances of bounded readings and of finite sums under a
continuous exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang
open LayerBridge.Capacity (mean_const mean_const_mul mean_le covariance_add covariance_scale)

variable {I : Type*} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

theorem abs_mean_le (hH : Continuous H) (hF : Continuous F) {M : ℝ} (hf : ∀ σ, |F σ| ≤ M) :
    |mean H F| ≤ M := by
  refine abs_le.mpr ⟨?_, mean_le hH hF fun σ => (abs_le.mp (hf σ)).2⟩
  have h := mean_le hH hF.neg (M := M) fun σ => neg_le.mp (abs_le.mp (hf σ)).1
  have he : mean H (fun σ => -F σ) = -mean H F := by
    simpa only [neg_one_mul] using mean_const_mul H F (-1)
  exact neg_le.mp (he.symm.trans_le h)

theorem abs_covariance_le (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    {M K : ℝ} (hM : 0 ≤ M) (hf : ∀ σ, |F σ| ≤ M) (hg : ∀ σ, |G σ| ≤ K) :
    |covariance H F G| ≤ 2 * (M * K) := by
  have h1 : |mean H (fun σ => F σ * G σ)| ≤ M * K := abs_mean_le hH (hF.mul hG) fun σ => by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hf σ) (hg σ) (abs_nonneg _) hM
  have h2 : |mean H F * mean H G| ≤ M * K := by
    rw [abs_mul]
    exact mul_le_mul (abs_mean_le hH hF hf) (abs_mean_le hH hG hg) (abs_nonneg _) hM
  exact (abs_sub _ _).trans (by linarith only [h1, h2])

theorem covariance_sum_right (hH : Continuous H) (hF : Continuous F) {κ : Type*} (t : Finset κ)
    {A : κ → (I → Spin N) → ℝ} (ht : ∀ i, Continuous (A i)) :
    covariance H F (fun σ => ∑ i ∈ t, A i σ) = ∑ i ∈ t, covariance H F (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, covariance, mul_zero, mean_const hH, sub_self]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [covariance_add hH hF (ht i) (continuous_finsetSum _ fun j _ => ht j), ih]

theorem covariance_sum_left (hH : Continuous H) (hF : Continuous F) {κ : Type*} (t : Finset κ)
    {A : κ → (I → Spin N) → ℝ} (ht : ∀ i, Continuous (A i)) :
    covariance H (fun σ => ∑ i ∈ t, A i σ) F = ∑ i ∈ t, covariance H (A i) F := by
  rw [covariance_comm, covariance_sum_right hH hF t ht]
  exact Finset.sum_congr rfl fun i _ => covariance_comm _ _ _

theorem covariance_scale_left (H F G : (I → Spin N) → ℝ) (t : ℝ) :
    covariance H (fun σ => t * F σ) G = t * covariance H F G := by
  rw [covariance_comm, covariance_scale, covariance_comm]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end

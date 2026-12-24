module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Perturb
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Linear
import Mathlib.Tactic

/-! The mixed increment of the logarithm of the partition function, when the
fields change on two disjoint sets of sites, is bounded by the marked paths
between the two sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang
open Predict (openKernel openKernel_nonneg)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h p q : V → SpinSpace N}

/-- The paths between two changes of the fields. -/
def coupling (J : V → V → ℝ) (h p q : V → SpinSpace N) : ℝ :=
  ∑ x, ∑ y, ‖p x‖ * ‖q y‖ * openKernel J h x y

private theorem covariance_linear_le (hK : HasPathBound N J)
    (hpq : ∀ x, p x = 0 ∨ q x = 0) (k : V → SpinSpace N) :
    |covariance (spins J k) (linear p) (linear q)| ≤ coupling J k p q := by
  have hs := continuous_spins J k
  have hc (u : SpinSpace N) (x : V) : Continuous fun σ : V → Spin N => ⟪u,(σ x).val⟫_ℝ :=
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))
  have h₁ : covariance (spins J k) (linear p) (linear q) =
      ∑ x, ∑ y, covariance (spins J k) (fun σ => ⟪p x,(σ x).val⟫_ℝ)
        (fun σ => ⟪q y,(σ y).val⟫_ℝ) := by
    have h₂ := FixedCenter.Large.Radial.covariance_sum hs (continuous_linear p) Finset.univ
      (A := fun y σ => ⟪q y,(σ y).val⟫_ℝ) fun y _ => hc (q y) y
    refine h₂.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_comm]
    refine (FixedCenter.Large.Radial.covariance_sum hs (hc (q y) y) Finset.univ
      (A := fun x σ => ⟪p x,(σ x).val⟫_ℝ) fun x _ => hc (p x) x).trans ?_
    exact Finset.sum_congr rfl fun x _ => covariance_comm _ _ _
  rw [h₁]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  by_cases hxy : x = y
  · subst hxy
    rcases hpq x with h | h <;> simp [h,covariance,mean]
  · exact hK k (p x) (q y) x y hxy

theorem coupling_nonneg (hJ : ∀ x y, 0 ≤ J x y) (h p q : V → SpinSpace N) :
    0 ≤ coupling J h p q := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
  mul_nonneg (by positivity) (openKernel_nonneg hJ x y)

omit [DecidableEq V] in
private theorem spins_square (J : V → V → ℝ) (h p q : V → SpinSpace N) (s t : ℝ) :
    (fun σ => spins J h σ + s * linear p σ + t * linear q σ) =
      spins J (h + (s • p + t • q)) := by
  funext σ
  rw [spins_add]
  simp only [linear,Pi.add_apply,Pi.smul_apply,inner_add_left,real_inner_smul_left,
    Finset.sum_add_distrib,Finset.mul_sum]
  ring

/-- The mixed increment is controlled by the paths at one corner of the square. -/
theorem abs_mixed_le (hJ : ∀ x y, 0 ≤ J x y) (hK : HasPathBound N J)
    (hpq : ∀ x, p x = 0 ∨ q x = 0) :
    |Real.log (partition (spins J h)) + Real.log (partition (spins J (h + (p + q)))) -
      (Real.log (partition (spins J (h + p))) + Real.log (partition (spins J (h + q))))| ≤
      Real.exp (2 * (∑ x, ‖p x‖ + ∑ x, ‖q x‖)) * coupling J h p q := by
  let δ := Real.exp (2 * (∑ x, ‖p x‖ + ∑ x, ‖q x‖)) * coupling J h p q
  have hc := continuous_spins J h
  have hp := continuous_linear p
  have hq := continuous_linear q
  have hb (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |covariance (fun σ => spins J h σ + s * linear p σ + t * linear q σ) (linear p) (linear q)| ≤
        δ := by
    rw [spins_square]
    refine (covariance_linear_le hK hpq _).trans ?_
    change _ ≤ Real.exp _ * coupling J h p q
    simp only [coupling]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left (openKernel_le hJ h _ x y) (by positivity)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
      zero_le_two)) (mul_nonneg (by positivity) (openKernel_nonneg hJ x y))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    · rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have e (k l : V → SpinSpace N) : spins J (k + l) = fun σ => spins J k σ + linear l σ :=
    funext (spins_add J k l)
  have e₂ : spins J (h + (p + q)) = fun σ => spins J h σ + linear p σ + linear q σ := by
    rw [← add_assoc,e (h + p) q,e h p]
  have h₁ := ExternalField.Mixed.log_partition_increment hc hp hq (δ := δ)
    fun s hs t ht => hb s t hs ht
  have h₂ := ExternalField.Mixed.log_partition_increment
    (H := fun σ => spins J h σ + linear p σ) (hc.add hp) (F := fun σ => -linear p σ) hp.neg hq (δ := δ) fun s hs t ht => by
      have h₃ : (fun σ => spins J h σ + linear p σ + s * -linear p σ + t * linear q σ) =
          fun σ => spins J h σ + (1-s) * linear p σ + t * linear q σ := by
        funext σ
        ring
      rw [h₃,covariance_neg_left,abs_neg]
      exact hb (1-s) t ⟨by linarith [hs.2],by linarith [hs.1]⟩ ht
  rw [e₂,e h p,e h q,abs_le]
  simp only [add_neg_cancel_right] at h₂
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end

module

public import ONModel3D.StatisticalMechanics.Prism.Convex
public import NonzeroQFT.HankelSpectrumMonotone
import Mathlib.Tactic.Ring

/-! Shifted Hankel forms of the cyclic transfer sequence, ising-ii/center.md,
lines 3 and 20–27, and prism/layer.md, lines 43–59. Even shifts give a
square and odd shifts use the positive transfer form. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X) {ι : Type*}

omit [SecondCountableTopology X] [T2Space X] in
theorem pairing_sum_left (s : Finset ι) (c : ι → ℝ) (f : ι → C(X,ℝ)) (g : C(X,ℝ)) :
    A.pairing (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * A.pairing (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pairing_line_left, ih]

omit [SecondCountableTopology X] [T2Space X] in
theorem pairing_sum_right (g : C(X,ℝ)) (s : Finset ι) (c : ι → ℝ) (f : ι → C(X,ℝ)) :
    A.pairing g (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * A.pairing g (f i) := by
  rw [pairing_symm, pairing_sum_left]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (A.pairing_symm _ _)

theorem evolve_sum (s : Finset ι) (c : ι → ℝ) (f : ι → C(X,ℝ)) :
    A.evolve (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • A.evolve (f i) := by
  ext x
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact A.pairing_sum_right (A.T x) s c f

theorem hankel_partition : HankelPositive A.partition := by
  intro I _ d c n
  let i := n / 2
  let j := n - i
  let F (m : ℕ) := ∑ a : I, c a • A.state (m + d a)
  have hp : 0 ≤ A.pairing (F i) (F j) := by
    have hj : j = i ∨ j = i+1 := by unfold j i; omega
    rcases hj with h | h
    · rw [h]
      exact integral_nonneg fun _ => mul_self_nonneg _
    · have he : F j = A.evolve (F i) := by
        unfold F
        rw [evolve_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← state_succ, show j + d a = i + d a + 1 by omega]
      rw [he]
      exact A.psd (F i)
  refine hp.trans_eq ?_
  unfold F
  rw [pairing_sum_left]
  simp only [pairing_sum_right, Finset.mul_sum, state_pairing]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show i + d a + (j + d b) = n + d a + d b by omega, mul_assoc]

theorem hankel_scaled {M : ℝ} (hm : 0 < M) :
    HankelPositive (fun n => A.partition n / M^n) := by
  intro I _ d c n
  have hp := A.hankel_partition I d (fun i => c i / M ^ d i) n
  refine (div_nonneg hp (pow_pos hm n).le).trans_eq ?_
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end

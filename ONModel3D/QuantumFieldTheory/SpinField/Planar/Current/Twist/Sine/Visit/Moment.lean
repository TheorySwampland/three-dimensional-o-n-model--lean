module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Pay
import Mathlib.Algebra.Order.Chebyshev

/-! The cube of the number of visited windows and the sum of their
fourth time moments together control the second moment of the sum
of the local times. The estimate is applied before removing the
inspection horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

open Current.Field.Trail (expectation duration time Radius Weight)

variable {R : Rotor V E} {B S : V → Finset V} {C δ κ d : ℝ}

theorem Dominated.expect {F : Weight V} (hf : Dominated B F) (hc : Cover B S κ d)
    (he : Entry R B S C δ) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 12 * κ^3 * δ ≤ 1) :
    expectation R F ≤ allowance κ d C * expectation R 1 := by
  open Current.Field.Trail in
    rw [expectation_apply,field_apply,ContinuousMap.sum_apply,Current.Field.Trail.total]
  rw [div_le_iff₀ (R.Z_pos 1),Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := mul_le_mul_of_nonneg_left (hf.route hc he hκ hd hC hδ hs x) (R.field x)
  rw [R.M_eq,Pi.one_apply,Real.sqrt_one,one_mul,R.weaken_one] at h
  rw [ContinuousMap.smul_apply,smul_eq_mul,Current.Field.Trail.half]
  unfold Current.Field.Trail.endAt at h
  linarith only [h]

def dwell (B : V → Finset V) (z : V) : Weight V := duration (B z) id

def test (B : V → Finset V) (a : ℝ) : Weight V :=
  (2*a) • (∑ z, dwell B z)^2 - a^2 • ∑ z, dwell B z ^ 4

theorem dwell_zero {T : Finset V} {q : Radius V} (hq : Intact T q.val)
    {z : V} (hz : z ∉ reached B T) : dwell B z q = 0 := by
  simp only [dwell,duration,ContinuousMap.sum_apply,id_eq]
  refine Finset.sum_eq_zero fun x hx => ?_
  have he : x ∉ T := fun h => hz (mem_reached.mpr ⟨x,h,hx⟩)
  change (1 : ℝ) - q.val x = 0
  rw [hq.2.2 x he, sub_self]

omit [Fintype V] [DecidableEq V] in
theorem fourth {A : Finset V} (f : V → ℝ) :
    (∑ z ∈ A, f z)^4 ≤ (A.card : ℝ)^3 * ∑ z ∈ A, f z ^ 4 := by
  have h₁ := sq_sum_le_card_mul_sum_sq (s := A) (f := f)
  have h₂ := sq_sum_le_card_mul_sum_sq (s := A) (f := fun z => f z ^ 2)
  simp only [← pow_mul] at h₂
  rw [show 4 = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)

theorem test_dominated (B : V → Finset V) (a : ℝ) : Dominated B (test B a) := by
  intro T q hq
  let f := fun z => dwell B z q
  have hf : (∑ z, f z) = ∑ z ∈ reached B T, f z :=
    (Finset.sum_subset (Finset.subset_univ _) fun _ _ hz => dwell_zero hq hz).symm
  have hg : (∑ z, f z ^ 4) = ∑ z ∈ reached B T, f z ^ 4 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    simp [f,dwell_zero hq hz]
  simp only [test,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    ContinuousMap.pow_apply,smul_eq_mul]
  change 2*a*(∑ z, f z)^2 - a^2*(∑ z, f z ^ 4) ≤ _
  rw [hf,hg,number]
  by_cases he : reached B T = ∅
  · simp [he]
  have hp : 0 < ((reached B T).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he))
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  have h := mul_le_mul_of_nonneg_left (fourth (A := reached B T) f) (sq_nonneg a)
  linarith only [h,sq_nonneg (((reached B T).card:ℝ)^3 - a * (∑ z ∈ reached B T, f z)^2)]

theorem moment (hc : Cover B S κ d) (he : Entry R B S C δ)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 12 * κ^3 * δ ≤ 1) (a : ℝ) :
    2*a * expectation R ((∑ z, dwell B z)^2) ≤
      allowance κ d C * expectation R 1 + a^2 * ∑ z, expectation R (dwell B z ^ 4) := by
  have h := (test_dominated B a).expect hc he hκ hd hC hδ hs
  rw [test,map_sub,map_smul,map_smul,map_sum,smul_eq_mul,smul_eq_mul] at h
  exact sub_le_iff_le_add.mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Localization
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine two unweighted estimates for the actual predictor.
The late spatial layers are interpolated with time decay. Earlier
layers pay only the polynomial volume loss of the input box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit

open Reference Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {r s C : ℝ} {H : ℕ}

/-- Unweighted time mixing on a single fine input. -/
def Temporal (hk : K.push q = q) (r C : ℝ) : Prop :=
  ∀ (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ),
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ‖centered hk t f‖ ≤ C * ((n+1:ℝ)*r^t) * ‖f‖

theorem early (ht : Temporal hk (r^2) C) (hC : 0 ≤ C) (hr : 0 < r) (hu : r < 1)
    (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) (j : ℕ) :
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ‖(source hk).slice cubes j (centered hk t f)‖ ≤ C * ((n+1:ℝ)*r^t) * ‖f‖ := by
  intro f
  refine (slice_norm hk j _).trans ((ht t n a).trans ?_)
  gcongr
  exact pow_le_of_le_one hr.le hu.le (by decide)

theorem late (ht : Temporal hk (r^2) C) (hs : Localization hk H (s^2) C)
    (hC : 0 ≤ C) (hr : 0 < r) (hs' : 0 < s)
    (t n : ℕ) (a : (↥(cubes.box n) → A) → ℝ) {j : ℕ} (hj : cutoff H n < j) :
    let f := (Hilbert.tests q).expand (cubes.box n) a
    ‖(source hk).slice cubes j (centered hk t f)‖ ≤
      ((j+1:ℝ)*s^j) * (C * ((n+1:ℝ)*r^t) * ‖f‖) := by
  intro f
  have hu : (source hk).slice cubes j (centered hk t f) =
      (source hk).slice cubes j ((step hk ^ t) f) := by
    cases j with
    | zero => omega
    | succ j => rw [centered,map_sub,map_smul,slice_one,smul_zero,sub_zero]
  have h₁ := (slice_norm hk j (centered hk t f)).trans (ht t n a)
  have h₂ := (congrArg (‖·‖) hu).le.trans (hs t n a j hj)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_right_comm r 2 t,pow_right_comm s 2 j]
  let u := (j+1:ℝ) * (n+1:ℝ)
  have hv : 1 ≤ u := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  let z := C^2 * (r^t)^2 * (s^j)^2 * ‖f‖^2
  calc
    _ = u * z := by unfold u z f; ring
    _ ≤ u^2 * z := mul_le_mul_of_nonneg_right (le_self_pow₀ hv (by decide)) (by unfold z; positivity)
    _ = _ := by unfold u z; ring

theorem weighted {M : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (hs : 0 < s) (hu : s < 1) (hM : 0 ≤ M)
    (h₀ : ∀ j, d j ≤ M)
    (h₁ : ∀ j, N < j → d j ≤ ((j+1:ℝ)*s^j)*M) (m l : ℕ) :
    ∑ j ∈ range l, weight m j * d j ≤
      (weight (m+1) N + ∑' j, weight (m+1) j * s^j) * M := by
  rw [← sum_filter_add_sum_filter_not (range l) (fun j => j ≤ N),add_mul]
  apply add_le_add
  · let U := (range l).filter fun j => j ≤ N
    have hc : U.card ≤ N+1 :=
      (card_le_card (show U ⊆ range (N+1) from fun _ hj =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))).trans_eq (card_range _)
    have hh (j : ℕ) (hj : j ∈ U) : weight m j * d j ≤ weight m N * M := by
      refine (mul_le_mul_of_nonneg_left (h₀ j) (zero_le_one.trans (weight_one m j))).trans ?_
      have hle := (mem_filter.mp hj).2
      unfold weight
      gcongr
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc,weight,weight,pow_succ']
    gcongr
    exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((weight_sum (m+1) hs hu).sum_le_tsum
    ((range l).filter (fun j => ¬j ≤ N)) (fun j _ =>
      mul_nonneg (zero_le_one.trans (weight_one _ _)) (pow_nonneg hs.le _))) hM)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  refine (mul_le_mul_of_nonneg_left (h₁ j (lt_of_not_ge (mem_filter.mp hj).2))
    (zero_le_one.trans (weight_one m j))).trans_eq ?_
  rw [weight,weight,pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit

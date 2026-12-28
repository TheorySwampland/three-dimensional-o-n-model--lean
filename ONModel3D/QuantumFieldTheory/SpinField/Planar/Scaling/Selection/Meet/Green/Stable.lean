module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A whole-line inverse controls the interior of a perturbed finite
segment, with an exponentially discounted boundary contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ C K B M δ : ℝ} {n : ℕ} {z : ℤ → H}
    {A A' : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}

/-- The pinned, whole-line linear inverse, tested only on finitely
supported vectors. P reads the prescribed columns at the central layer. -/
def Inverse (A : ℤ → H × H × H →L[ℝ] G) (P : H →L[ℝ] X) (γ C : ℝ) : Prop :=
  ∀ n : ℕ, ∀ z : ℤ → H, (∀ i : ℤ, n < i.natAbs → z i = 0) →
    ∀ R ≥ (0:ℝ), ‖P (z 0)‖ ≤ R →
      (∀ i, ‖A i (neighbors z i)‖ ≤ R * discount γ i) →
      ∀ i, ‖z i‖ ≤ C*R * discount γ i

/-- On the finite segment, the center and the true linearized sources
are small. The bound B may be much larger than the input bound M. -/
structure Segment (A A' : ℤ → H × H × H →L[ℝ] G) (P : H →L[ℝ] X)
    (n : ℕ) (z : ℤ → H) (B M δ : ℝ) : Prop where
  prior : ∀ i : ℤ, i.natAbs ≤ n → ‖z i‖ ≤ B
  central : ‖P (z 0)‖ ≤ M
  source : ∀ i : ℤ, i.natAbs < n → ‖A' i (neighbors z i)‖ ≤ M
  near : ∀ i : ℤ, i.natAbs < n → ‖A i - A' i‖ ≤ δ

theorem Segment.local_bound (h : Segment A A' P n z B M δ)
    (hγ : 0 ≤ γ) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hb : ∀ i, ‖A i‖ ≤ K)
    {U : ℝ} (hU : 0 ≤ U) (hu : ∀ i, ‖trim n z i‖ ≤ U * discount γ i) (i : ℤ) :
    ‖A i (neighbors (trim n z) i)‖ ≤
      (M + K * B * exp (-γ * n) + δ * U * exp γ) * discount γ i := by
  have hm := (norm_nonneg _).trans h.central
  have hB := (norm_nonneg _).trans (h.prior 0 (by simp))
  have hd := (discount_pos γ i).le
  by_cases hi : i.natAbs < n
  · have hs : ‖A' i (neighbors (trim n z) i)‖ ≤ M := by
      rw [trim_inside hi]
      exact h.source i hi
    have he := ((A i - A' i).le_opNorm (neighbors (trim n z) i)).trans
      (mul_le_mul (h.near i hi) (neighbors_growth hγ hU hu i) (norm_nonneg _) hδ)
    rw [_root_.sub_apply] at he
    have hm' := hs.trans (le_mul_of_one_le_right hm (discount_one hγ i))
    have ht := (norm_sub_norm_le _ _).trans he
    linarith only [ht, hm', mul_nonneg (mul_nonneg (mul_nonneg hK hB)
      (exp_pos (-γ*n)).le) hd]
  have hw : 1 ≤ exp (-γ * n) * discount γ i := by
    rw [discount, ← Real.exp_add, Real.one_le_exp_iff, neg_mul]
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_not_gt hi) hγ)
  refine ((A i).le_opNorm _).trans ((mul_le_mul (hb i)
    (neighbors_trim hB h.prior i) (norm_nonneg _) hK).trans ?_)
  have he := le_mul_of_one_le_right (mul_nonneg hK hB) hw
  linarith only [he, mul_nonneg hm hd,
    mul_nonneg (mul_nonneg (mul_nonneg hδ hU) (exp_pos γ).le) hd]

/-- Absorb a perturbation chosen solely in terms of the whole-line
inverse norm, independently of the size of the real source. -/
theorem Inverse.interior (h : Inverse A P γ C) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hb : ∀ i, ‖A i‖ ≤ K)
    (he : C * δ * exp γ ≤ 1/2) (hs : Segment A A' P n z B M δ)
    {j : ℤ} (hj : j.natAbs ≤ n) :
    ‖z j‖ ≤ 2*C * (M + K * B * exp (-γ * n)) * discount γ j := by
  obtain ⟨U,hU,hu,i,hi⟩ := peak n z γ
  have hm := (norm_nonneg _).trans hs.central
  have hB := (norm_nonneg _).trans (hs.prior j hj)
  let R := M + K * B * exp (-γ * n) + δ * U * exp γ
  have ht : M ≤ R := by
    unfold R
    exact (le_add_of_nonneg_right
      (by positivity : 0 ≤ K*B*exp (-γ*n))).trans (le_add_of_nonneg_right (by positivity))
  have hc : ‖P (trim n z 0)‖ ≤ R := by
    simpa only [trim, Int.natAbs_zero, Nat.zero_le, ite_true] using hs.central.trans ht
  have hg := h n (trim n z) (fun _ hx => ite_eq_right (not_le.mpr hx)) R (hm.trans ht)
    hc (hs.local_bound hγ hK hδ hb hU hu) i
  rw [hi] at hg
  have h₁ := le_of_mul_le_mul_right hg (discount_pos γ i)
  have h₂ : U ≤ 2*C * (M + K * B * exp (-γ * n)) := by
    unfold R at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_right he hU]
  simpa only [trim, ite_eq_left hj] using
    (hu j).trans (mul_le_mul_of_nonneg_right h₂ (discount_pos γ j).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

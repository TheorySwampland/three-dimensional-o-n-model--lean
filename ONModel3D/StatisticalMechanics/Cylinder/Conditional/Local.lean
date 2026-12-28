module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Association
import Mathlib.Tactic

/-! Bounded readings supported on a finite set of signs. Their covariance is controlled by single-sign pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (unit)
open Sign (action)

variable {I : Type} {N : ℕ+} {A B : ℝ} {X Y : (I → ℤˣ) → ℝ} {s t : Finset I}

structure Local (X : (I → ℤˣ) → ℝ) (s : Finset I) (A : ℝ) : Prop where
  bound : ∀ ε, |X ε| ≤ A
  read : ∀ ε δ, (∀ i ∈ s, ε i = δ i) → X ε = X δ

theorem Local.nonneg (hx : Local X s A) : 0 ≤ A := (abs_nonneg _).trans (hx.bound 1)

theorem Local.mono (hx : Local X s A) (hs : s ⊆ t) (hA : A ≤ B) : Local X t B :=
  ⟨fun ε => (hx.bound ε).trans hA, fun ε δ h => hx.read ε δ fun i hi => h i (hs hi)⟩

theorem Local.mul [DecidableEq I] (hx : Local X s A) (hy : Local Y t B) :
    Local (fun ε => X ε * Y ε) (s ∪ t) (A * B) := by
  refine ⟨fun ε => ?_, fun ε δ h => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hx.bound ε) (hy.bound ε) (abs_nonneg _) hx.nonneg
  · exact congrArg₂ (· * ·) (hx.read ε δ fun i hi => h i (mem_union_left _ hi))
      (hy.read ε δ fun i hi => h i (mem_union_right _ hi))

theorem local_bit (i : I) : Local (bit i) {i} 1 :=
  ⟨fun ε => (bit_abs i ε).le, fun _ _ h => congrArg unit (h i (mem_singleton_self _))⟩

def influence (σ : I → Spin N) (s : Finset I) (A : ℝ) (ε : I → ℤˣ) :=
  A * ∑ i ∈ s, signed σ i ε

theorem Local.increment (hx : Local X s A) (σ : I → Spin N) {b d : I → Bool} (h : b ≤ d) :
    |X (encode σ d) - X (encode σ b)| ≤ influence σ s A (encode σ d) -
      influence σ s A (encode σ b) := by
  have hn (i : I) (_ : i ∈ s) := sub_nonneg.mpr (signed_mono σ i h)
  rw [influence, influence, ← mul_sub, ← sum_sub_distrib]
  by_cases hs : ∀ i ∈ s, b i = d i
  · have he : X (encode σ b) = X (encode σ d) := hx.read _ _ fun i hi =>
      congrArg (fun u => FixedCenter.Large.Radial.toUnit u * polarity σ i) (hs i hi)
    rw [he, sub_self, abs_zero]
    exact mul_nonneg hx.nonneg (sum_nonneg hn)
  · push Not at hs
    obtain ⟨i,hi,hd⟩ := hs
    have hi' := h i
    have hv : signed σ i (encode σ d) - signed σ i (encode σ b) = 2 := by
      rw [signed_encode, signed_encode]
      generalize b i = x, d i = y at hd hi' ⊢
      cases x <;> cases y <;> first | exact absurd rfl hd |
        exact absurd hi' (by decide : ¬ (true ≤ false)) | norm_num [FixedCenter.Large.Radial.toUnit, unit]
    refine (abs_sub _ _).trans ((add_le_add (hx.bound _) (hx.bound _)).trans ?_)
    rw [← mul_two, ← hv]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hi) hx.nonneg

theorem Local.plus (hx : Local X s A) (σ : I → Spin N) :
    Monotone fun b => influence σ s A (encode σ b) + X (encode σ b) := by
  intro b d h
  linarith only [(abs_le.mp (hx.increment σ h)).1]

theorem Local.minus (hx : Local X s A) (σ : I → Spin N) :
    Monotone fun b => influence σ s A (encode σ b) - X (encode σ b) := by
  intro b d h
  linarith only [(abs_le.mp (hx.increment σ h)).2]

variable [Fintype I] [DecidableEq I]

def link (H : (I → Spin N) → ℝ) (σ : I → Spin N) (s t : Finset I) :=
  ∑ i ∈ s, ∑ j ∈ t, |corr H σ i j|

theorem link_nonneg (H : (I → Spin N) → ℝ) (σ : I → Spin N) (s t : Finset I) :
    0 ≤ link H σ s t := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem link_comm (H : (I → Spin N) → ℝ) (σ : I → Spin N) (s t : Finset I) :
    link H σ s t = link H σ t s := by
  rw [link, link, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (corr_comm H σ _ _)

theorem Local.cov_le [AddCommGroup I] (hx : Local X s A) (hy : Local Y t B)
    {β : ℝ} (hβ : 0 ≤ β) (p : Site →+ I) (h : ℝ) (σ : I → Spin N) :
    |cov (action β p h) σ X Y| ≤ A * B * link (action β p h) σ s t := by
  let H := action (N := N) β p h
  refine (cov_dominate (σ := σ) (X := X) (Y := Y) (U := influence σ s A)
    (V := influence σ t B) hβ p h (hx.plus σ) (hx.minus σ) (hy.plus σ) (hy.minus σ)).trans ?_
  unfold influence
  rw [cov_mul, cov_comm, cov_mul, ← mul_assoc, cov_comm, cov_sum, link]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (mul_nonneg hx.nonneg hy.nonneg)
  rw [cov_comm, cov_sum]
  refine sum_le_sum fun j _ => ?_
  rw [cov_comm]
  have he : |cov H σ (signed σ i) (signed σ j)| = |corr H σ i j| := by
    unfold signed
    rw [cov_mul]
    rw [cov_comm H σ (bit i), cov_mul, cov_comm H σ (bit j), abs_mul, abs_mul,
      FixedCenter.Large.Sign.abs_unit, FixedCenter.Large.Sign.abs_unit, one_mul, one_mul]
    rfl
  exact (le_abs_self _).trans_eq he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end

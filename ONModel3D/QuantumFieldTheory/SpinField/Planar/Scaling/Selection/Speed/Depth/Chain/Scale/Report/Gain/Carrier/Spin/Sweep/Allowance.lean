module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Weight
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a single exponent before the spatial weight is chosen.
It pays for accumulated translations, unrefined columns and the
discounted coefficient estimate at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed Represented)
open Recursion (Moving Rigid Visible Detects residual)
open Couple (solve total)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

theorem shift_power (R m a : ℕ) :
    ∃ b : ℕ, ∀ {σ : Type} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
    ∀ C ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 3*depth y R s+1,
      C*(j+1)*(width m:ℝ)^(3*j)*y s^(-(a:ℝ)) ≤ y s^(-(b:ℝ)) := by
  have hw : 1 ≤ (width m:ℝ) := by exact_mod_cast width_pos m
  have hW : 1 ≤ 2*(width m:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hw)
  obtain ⟨b,hb⟩ := power_price R _ hW
  refine ⟨b+a,?_⟩
  intro σ F y hy C hC
  filter_upwards [hy.pos,hb hy C hC] with s hs he j hj
  rw [Nat.cast_add,show -((b:ℝ)+a) = -b + -a by ring,Real.rpow_add hs]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ he) (Real.rpow_nonneg hs.le _)
  rw [mul_assoc C,pow_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  refine le_trans ?_ (pow_le_pow_right₀ hW (show j ≤ 3*depth y R s+2 by omega))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self))
    (by positivity)

def Allowance (I : Type) [Fintype I] (R m a b : ℕ) (D r γ : ℝ) : Prop :=
  ∀ {σ : Type} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
    (∀ C ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 3*depth y R s+1,
      C*(j+1)*(width m:ℝ)^(3*j)*y s^(-(a:ℝ)) ≤ y s^(-(b:ℝ))) ∧
    (∀ A ≥ (0:ℝ), ∀ᶠ s in F, ∀ j ≤ 2*depth y R s,
      A*exp (γ*((j:ℤ)-depth y R s).natAbs) ≤ y s^(-(b:ℝ))) ∧
    ∀ P ≥ (0:ℝ), ∀ᶠ s in F, P ≤ y s^(-(b:ℝ)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q : ℕ → Letters A} {H : History I q} {h : ∀ j S x, 0 < entries (q j) S x} {k : ℕ}
        {d : ℝ}, H.Estimates h k (3*depth y R s+1) d D r (y s) →
        ∀ j ≤ 2*depth y R s, H.expense D r (y s) j ≤ y s^(-(b:ℝ))

private theorem more {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) {a b : ℕ} (ha : a ≤ b) :
    y^(-(a:ℝ)) ≤ y^(-(b:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_ge hy hy' (neg_le_neg (Nat.cast_le.mpr ha))

theorem allowance (I : Type) [Fintype I] (R m a : ℕ) {D r γ : ℝ}
    (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hγ : 0 ≤ γ) :
    ∃ b : ℕ, Allowance I R m a b D r γ := by
  obtain ⟨b₁,h₁⟩ := shift_power R m a
  obtain ⟨b₂,h₂⟩ := coefficient_power R γ hγ
  obtain ⟨b₃,h₃⟩ := History.expense_power I hD hr R
  refine ⟨b₁+b₂+b₃,?_⟩
  intro σ F y hy
  have hs := hy.pos.and (hy.zero.eventually_le_const one_pos)
  refine ⟨fun C hC => ?_,fun A hA => ?_,fun P hP => ?_⟩
  · filter_upwards [hs,h₁ hy C hC] with s hs ht j hj
    exact (ht j hj).trans (more hs.1 hs.2 (by omega))
  · filter_upwards [hs,h₂ hy A hA] with s hs ht j hj
    exact (ht j hj).trans (more hs.1 hs.2 (by omega))
  filter_upwards [hs,h₂ hy P hP,h₃ hy] with s hs hc he
  refine ⟨?_,?_⟩
  · have h := hc (depth y R s) (by omega)
    rw [sub_self,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at h
    exact h.trans (more hs.1 hs.2 (by omega))
  intro A _ _ _ q H h k d e j hj
  exact (he e j (by omega)).trans (more hs.1 hs.2 (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

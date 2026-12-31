module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Cost
import Mathlib.Tactic.Positivity

/-! Extend bounds on normalized inputs to arbitrary tests. A price
without cancellation applies both to a signed error row and to the
reference probability row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual

open Finset Reference UniqueCFT.Report
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance
open Reverse (Test Row Cost normAt normAt_nonneg normAt_power normAt_two normAt_mono lift)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N s k a : ℕ} {B : ℝ} {q : Letters A} {F : Row A s}

def Priced (q : Letters A) (k a : ℕ) (B : ℝ) (F : Row A s) : Prop :=
  ∀ N (h : N ≤ s) (f : Test A N), |F (lift h f)| ≤ B*(1+N)^a*normAt q k f

theorem priced (h : Cost q k a B F) : Priced q k a B F := h.bound

theorem unit (hq : ∀ S x, 0 < entries q S x) (hk : 2 ≤ k) (G : Row A N)
    (hg : ∀ f, Moment (table q hq (box N)) k 1 f → |G f| ≤ B) (f : Test A N) :
    |G f| ≤ B*normAt q k f := by
  rcases (normAt_nonneg q k f).eq_or_lt with h|h
  · have hz := (normAt_mono q hk f).trans_eq h.symm
    rw [normAt_two] at hz
    have he := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    have hf : f = 0 := by
      funext x
      have h₁ := (Hilbert.sample q hq).average_expand (show box N ⊆ box N from le_rfl) f x
      rw [he,map_zero] at h₁
      exact h₁.symm
    rw [← h,hf,map_zero,abs_zero,mul_zero]
  have hk' : 0 < k := by omega
  have hf : Moment (table q hq (box N)) k 1 ((normAt q k f)⁻¹ • f) := by
    refine ⟨zero_le_one,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),mul_pow]
    rw [Law.mean_const_mul,← normAt_power hq hk',← mul_pow,inv_mul_cancel₀ h.ne']
  have h₁ := hg _ hf
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h] at h₁
  rwa [mul_comm B]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual
end

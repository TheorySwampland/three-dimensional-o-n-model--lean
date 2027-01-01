module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upgrade a bounded-test displacement estimate to one priced
by the fourth moment, using the second-moment price for the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Reverse (normAt_power)

theorem truncate (hq : ∀ S x, 0 < entries Q S x)
    (f : Test A n) (hf : normAt Q 4 f ≤ 1) (hD : 0 < D) :
    ∃ g : Test A n, (∀ x, |g x| ≤ 1) ∧ normAt Q 2 (f-D • g) ≤ D⁻¹ := by
  let g : Test A n := fun x => if |f x| ≤ D then D⁻¹*f x else 0
  refine ⟨g,fun x => ?_,?_⟩
  · unfold g
    split
    · rwa [abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD,mul_one]
    simp
  have ht (x) : |(f-D • g) x|^2 ≤ (D⁻¹)^2*|f x|^4 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    unfold g
    split
    · rw [mul_inv_cancel_left₀ hD.ne',sub_self,abs_zero]
      exact (by norm_num : (0:ℝ)^2 = 0).trans_le (by positivity)
    rename_i hx
    rw [mul_zero,sub_zero,show (4:ℕ) = 2*2 by decide,pow_mul,← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [le_inv_mul_iff₀ hD,sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (abs_nonneg _)
  have he := (table Q hq (box n)).mean_mono ht
  rw [← normAt_power hq two_pos,Law.mean_const_mul,← normAt_power hq (by decide : 0 < 4)] at he
  have hu := he.trans (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (normAt_nonneg ..) hf))
  nlinarith only [hu,inv_pos.mpr hD]

theorem interpolate (hq : ∀ S x, 0 < entries Q S x)
    (hD : 0 < D) (hC : 0 ≤ C)
    (h : ∀ f : Test A N, (∀ x, |f x| ≤ 1) → |F f| ≤ T)
    (hp : ∀ f : Test A N, |F f| ≤ C*normAt Q 2 f) (f : Test A N) :
    |F f| ≤ (D*T+C*D⁻¹)*normAt Q 4 f := by
  refine Update.Dual.unit hq (by decide) F (fun g hg => ?_) f
  obtain ⟨a,ha,ht⟩ := truncate hq g ((Update.Ring.moment_iff hq (by decide : 0 < 4) g).mp hg) hD
  have hu := (hp _).trans (mul_le_mul_of_nonneg_left ht hC)
  rw [map_sub,map_smul,smul_eq_mul] at hu
  refine le_trans (le_of_eq ?_) ((abs_add_le (D*F a) (F g-D*F a)).trans
    (add_le_add ?_ hu))
  · congr 1; ring
  rw [abs_mul,abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left (h _ ha) hD.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end

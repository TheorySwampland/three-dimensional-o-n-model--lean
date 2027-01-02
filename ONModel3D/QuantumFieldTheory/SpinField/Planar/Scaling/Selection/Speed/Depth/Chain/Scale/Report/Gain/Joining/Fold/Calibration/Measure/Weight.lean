module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Control the finite reconstruction of a sparse observable after paying for its diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Finset Filter Metric
open Translation.Reversal.Monomial (touch touch_bound)
open Packet (scaled price)
open Real (exp)
open Reflect.Readout (Reads)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {Z : Tilt A} {M : Finset Site} {F : Test A} {a p : ℕ}
    {δ K B ρ D E : ℝ} {t : ℂ}

def pinWeight (Z : Tilt A) (M : Finset Site) (F : Test A) (t : ℂ) (v : ↥M → A) :=
  (F (Translation.complete M v):ℂ) * touch Z M v t

theorem norm_pin (h : Z.Disk δ K) (ht : t ∈ ball (0:ℂ) δ) (hp : M.card ≤ p)
    (hf : Reads M F) (B ρ : ℝ) (a : ℕ) (v : ↥M → A) :
    ‖pinWeight Z M (Translation.Packet.scaled B ρ a F) t v‖ ≤
      (Translation.Packet.price B ρ a)⁻¹ * 2^p := by
  rw [pinWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,Translation.Packet.scaled,abs_mul,
    abs_of_pos (inv_pos.mpr (show 0 < Translation.Packet.price B ρ a from Real.exp_pos _)),abs_of_nonneg (hf.pos _)]
  exact mul_le_mul (mul_le_of_le_one_right (by unfold Translation.Packet.price; positivity) (hf.unit _))
    (touch_bound h ht hp _) (norm_nonneg _) (by unfold Translation.Packet.price; positivity)

variable [Fintype A]

def pinCount (A : Type) [Fintype A] (p : ℕ) : ℝ := (Fintype.card A:ℝ)^p * 2^p

theorem pin_estimate (h : Z.Disk δ K) (ht : t ∈ ball (0:ℂ) δ) (hp : M.card ≤ p)
    (hf : Reads M F) (B ρ : ℝ) (a : ℕ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (J : (↥M → A) → ℂ)
    (hJ : ∀ w, ‖J w‖ ≤ D * Translation.Packet.price B ρ a * E) :
    ‖∑ w, pinWeight Z M (Translation.Packet.scaled B ρ a F) t w * J w‖ ≤
      pinCount A p * D * E := by
  have hP : 0 < Translation.Packet.price B ρ a := Real.exp_pos _
  have hh : (Fintype.card (↥M → A):ℝ) ≤ (Fintype.card A:ℝ)^p := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A)) hp
  refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ ((2:ℝ)^p * D * E)
    (fun w _ => ?_)).trans ?_)
  · rw [norm_mul]
    refine (mul_le_mul (norm_pin h ht hp hf B ρ a w) (hJ w)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [nsmul_eq_mul,card_univ]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by unfold pinCount; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

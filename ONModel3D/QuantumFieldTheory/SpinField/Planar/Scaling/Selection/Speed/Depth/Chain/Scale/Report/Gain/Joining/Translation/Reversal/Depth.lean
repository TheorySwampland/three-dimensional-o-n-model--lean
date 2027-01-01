module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Central
import Mathlib.Tactic.Positivity

/-! Keep one fixed depth multiplier for every approximation of a given family of zones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

open Translation.Packet (inside contains Interior)
open Placement (ancestor)
open Block (width)
local notation "base" => (width m:ℝ)

theorem long_enough {b : ℝ} (hb : 1 ≤ b) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, 1 ≤ n → C*b^n ≤ (2:ℝ)^(q*n) := by
  obtain ⟨q,hq⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop (max C 1*b))).exists
  have h₁ := le_max_right C 1
  have hp : 1 ≤ max C 1*b := one_le_mul_of_one_le_of_one_le h₁ hb
  refine ⟨q,Nat.one_le_iff_ne_zero.mpr ?_,fun n hn => ?_⟩
  · rintro rfl
    rw [pow_zero] at hq
    exact hq.not_ge hp
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hp) hq.le n)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((le_max_left C 1).trans (le_self_pow₀ h₁ (by omega))) (pow_nonneg (zero_le_one.trans hb) _)

theorem multi_count (geo : Geometry m H r u δ) {b : ℝ} {Z : ℕ → Finset Site}
    (hb : 1 ≤ b) (hZ : ∀ᶠ n in atTop, Packet.inside (Z n) (C*b^n)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ n in atTop,
      (region m (Z n) (q*n+1)).card ≤ (box (m+1)).card := by
  obtain ⟨q,hq,hu⟩ := long_enough (C := C) hb
  refine ⟨q,hq,?_⟩
  filter_upwards [hZ,eventually_ge_atTop 1] with n hn he
  exact region_count geo (fun x hx =>
    (hn x hx).trans ((hu n he).trans (le_mul_of_one_le_left (by positivity) (by simp))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end

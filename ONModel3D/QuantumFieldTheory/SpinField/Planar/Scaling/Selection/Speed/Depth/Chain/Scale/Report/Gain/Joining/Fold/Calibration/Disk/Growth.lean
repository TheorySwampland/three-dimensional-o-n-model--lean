module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Restriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recover the microscopic reading after scaling the test on the chosen smaller disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {T : ℕ → Tilt A} {x : MarkedTable A} [MeasurableSingletonClass A]

theorem PaidAt.bound (hp : PaidAt m H x Z N p s B c)
    (geo : Geometry m H r u δ) (hs : 0 < s) (hB : 1 ≤ B) (hc : 0 < c)
    (hc' : c ≤ Real.log 2 / 4)
    (hn : 8*n ≤ N) (hm : M ⊆ Translation.window n) (hw : M.card ≤ p)
    (hv : ∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a))
    (hf : Reads M F) {z : ℂ} (hz : z ∈ ball 0 (s/2)) :
    ‖Z.mean ∅ F z‖ ≤ B*exp (B*(s/2)) * exp (B*‖z‖*(a+2:ℝ)) := by
  let ρ := ‖z‖ + (s/2)/(a+1:ℝ)
  have ht : ‖z‖ < s/2 := by simpa using hz
  have hh : ρ ≤ s := by
    have hu : s/2/(a+1:ℝ) ≤ s/2 := div_le_self (by positivity) (by simp)
    unfold ρ
    linarith only [ht,hu]
  have hρ : ‖z‖ < ρ := lt_add_of_pos_right _ (by positivity)
  have hn' := (norm_nonneg _).trans_lt hρ
  obtain ⟨U,d,_,_,hD⟩ := hp n hn M hm hw a hv F hf ρ hn' hh
  have he := hD.bound geo hn' hc.le hc' (zero_le_one.trans hB)
    (show z ∈ ball (0:ℂ) ρ by simpa using hρ)
  rw [Packet.recover_mean Z F B ρ a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < Packet.price B ρ a from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left he (by unfold Packet.price; positivity)).trans_eq ?_
  rw [Packet.price,mul_left_comm,← Real.exp_add,mul_assoc B (exp _),← Real.exp_add]
  have hhρ : ρ*((a:ℝ)+1) = ‖z‖*((a:ℝ)+1)+s/2 := by
    unfold ρ
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc B ρ,hhρ]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end

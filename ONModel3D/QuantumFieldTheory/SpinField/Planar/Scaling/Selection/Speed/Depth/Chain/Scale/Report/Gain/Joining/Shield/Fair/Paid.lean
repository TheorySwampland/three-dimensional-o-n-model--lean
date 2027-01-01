module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Ledger
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
/-! Recover the exact list of frozen supports behind each numerical budget. This avoids dividing by a possibly zero marked mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Turn.Draw (Marked Mark Choice assemble output title_singleton mem_output)
variable {v : Marked} {z b : Reading}

open Translation.Reversal.Average (rise branches)
open Translation.Reversal (raw feeAt)

variable {U : ℕ → Finset Site} {j N : ℕ} {C K y₀ y : ℝ} {M₀ : Finset Site} {b₀ : Reading}

theorem Reached.stored (h : Reached m H U t z C K M₀ b₀ y₀ j M b y) :
    ∃ L, Stored m H U t z M₀ b₀ j M b L ∧ y = y₀ * payment C K L := by
  induction h with
  | start => exact ⟨∅,.start,by rw [payment,prod_empty,mul_one]⟩
  | step _ hv ha ih =>
    obtain ⟨L,hs,rfl⟩ := ih
    exact ⟨_,hs.step hv ha,by rw [hs.valid.payment_eq,raw,mul_assoc]⟩

variable {L : Finset SlotIndex} {D₀ R : ℝ}

theorem Valid.pay (h : Valid H U j L) (T : Finset (Finset Site))
    (hc : 0 ≤ y₀) (hC : 0 ≤ C) (hK : 0 ≤ K) (hl : C ≤ R) (hk : K ≤ D₀)
    (he : ‖b T‖ ≤ y₀ * payment C K (append L j T)) :
    ‖b T‖ ≤ y₀ * payment C K L * ∏ X ∈ T, ‖feeAt R D₀ (j+1) X‖ := by
  rw [h.payment_eq,← mul_assoc] at he
  have hr := hC.trans hl
  have hd := hK.trans hk
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc
    (prod_nonneg fun _ _ => norm_nonneg _)))
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun X _ => ?_
  rw [feeAt,feeAt,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end

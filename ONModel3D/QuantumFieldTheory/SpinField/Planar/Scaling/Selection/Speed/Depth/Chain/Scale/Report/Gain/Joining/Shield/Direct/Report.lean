module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Finish
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Payment
import Mathlib.Tactic.Positivity

/-! A single measurement of each frozen chart suffices for the direct marked estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

open Translation.Packet (grid seedRegister)
open Translation.Attach (starts)
open Translation.Reversal (refundAt inserted tariff)
open Translation.Reversal.Direct (Prepared Bill)
variable {B y ρ c : ℝ} {A : Type} [MeasurableSpace A] {Z : Translation.Tilt A}
    {g f : Finset Site → ℂ}

theorem refund (hρ : 0 < ρ) (W : Finset Site) (B : ℝ) :
    ‖refundAt ρ W‖ * (B/4*ρ^W.card) ≤ B/4 := by
  rw [refundAt,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
    mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'),mul_one]

theorem physical_bill (geo : Geometry m H r u δ)
    (hp : Prepared m H U N Z t g C K ρ c)
    (hB : 0 ≤ B) (hy : y ≤ Real.exp (c*N)) (ht : t ≠ 0)
    (ho : ∀ W ∈ starts (grid Z.zone hp.nonneg) (seedRegister m M) Z.zone,
      ∃ J, Exact m H U t N (M ∪ W) (inserted f W) J ∧
        ∀ L, Delivered m H U N (M ∪ W) L →
          ‖J L‖ ≤ (B/4*ρ^W.card) * (‖t‖^degree L * payment C K L)) :
    Bill m H U N Z M t g f (feeAt C K) ρ (tariff m H C ρ*‖t‖) B y := by
  refine hp.bill hy ?_
  intro W hW
  obtain ⟨J,he,hf⟩ := ho W hW
  rw [first,← hp.plain.start]
  refine complete geo ht hB he hf (Nat.zero_add _) Route.start he.initial ?_
  rw [payment,prod_empty,mul_one]
  exact refund hp.first W B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end

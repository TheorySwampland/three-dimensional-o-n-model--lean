module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Blank

/-! Follow the same observation on each admissible branch up to the stopping depth. -/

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

open Translation.Reversal (lastCost)
variable {B y : ℝ} {α : ℂ}

theorem complete (geo : Geometry m H r u δ) (h₀ : t ≠ 0) (hB : 0 ≤ B)
    (he : Exact m H U t N M₀ b₀ J)
    (hf : ∀ L, Delivered m H U N M₀ L →
      ‖J L‖ ≤ y * (‖t‖^degree L * payment C K L))
    {n : ℕ} (hj : j+n = N) (h : Route m H U M₀ j M L)
    (hm : Fair.Matches H U t J j M L b)
    (hα : ‖α‖ * (y * payment C K L) ≤ B/4) :
    Translation.Reversal.Direct.Final m H U t (feeAt C K) (lastCost C K N t) B j
      (M.image (index 0 m)) (outside H (U (j+1)) M) b α n := by
  induction n generalizing j M L b α with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [Translation.Reversal.Direct.Final]
    intro T hT
    exact terminal hm h.valid hT h₀ (hf _ ⟨M,L,h,T,hT,rfl⟩) hα
  | succ n ih =>
    rw [Translation.Reversal.Direct.Final]
    intro v hv
    by_cases ha : v.1 ⊆ outside H (U (j+1)) M
    · have hs := he.step j (by omega) M L h v hv ha
      exact ih (j := j+1) (by omega) (h.step hv ha)
        (move geo hm h.valid hv ha hs) (charge h.valid hB hα v.1)
    rw [excluded ha]
    exact blank hB (fun _ => norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end

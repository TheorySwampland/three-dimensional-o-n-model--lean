module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Production

/-! The full payment is exactly refunded by the normalization of each activated branch, including the empty branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

variable {b q : ℂ → Reading} {L : History}

variable {σ η K : ℝ} {ω : ℕ → Finset Site → ℂ}

variable {b' : ℂ → Reading} {α : ℂ}

theorem cancel_bill (hw : ∀ i X, w i t X ≠ 0)
    (h : RepresentsPacket t H (q t) (b t)) (L : History) :
    bill w (sweep m H U w j b q) j L t = walk m H U j b L t := by
  induction L generalizing j b q with
  | nil =>
    rw [bill,sweep,walk]
    dsimp only
    rw [h _ (mem_packets.mp (empty_packet H ∅)).2]
    simp [restore,size]
  | cons V L ih =>
    have hs : scale (w j t) V ≠ 0 := prod_ne_zero_iff.mpr fun X _ => hw j X
    rw [bill,sweep_follow]
    dsimp only
    rw [ih (j := j+1) (b := step m H U w j b V)
      (q := fun z => restore z (step m H U w j b V z)) (fun _ _ => rfl),walk]
    apply Eq.symm
    refine walk_scale (fun T => ?_) _
    change _ = scale (w j t) V * ((scale (w j t) V)⁻¹ * _)
    rw [mul_inv_cancel_left₀ hs]
    rfl

theorem cancel_family (hw : ∀ i z X, w i z X ≠ 0) (Z : Tilt A) (f : Test A)
    (W : Finset Site) (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) :
    bill w (family m H U w Z f W) 1 = walk m H U 1 (rawMarked Z f W) := by
  funext L z
  exact cancel_bill (fun i => hw i z) (marked_exact Z f W z H) L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end

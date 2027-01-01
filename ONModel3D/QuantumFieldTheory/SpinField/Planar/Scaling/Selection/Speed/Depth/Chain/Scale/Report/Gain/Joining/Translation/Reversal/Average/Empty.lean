module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Child

/-! There is a single draw on the empty output, with unit multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average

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

open Turn
open Turn.Draw (Marked)
variable {T : Finset (Finset Site)} {v₀ : Marked}

theorem assemble_empty (c : Draw.Choice m H S ∅) : Draw.assemble c = ∅ := by
  ext X
  simp [Draw.mem_assemble]

theorem lift_empty (b : Reading) : lift m H S t b ∅ = b ∅ := by
  simp [lift,assemble_empty,size,Draw.cost]

theorem child_empty (hH : 0 ≤ H) : child m H S D t z b Draw.empty ∅ = b ∅ := by
  simp [child,pass,Draw.empty,assemble_empty,size,Draw.cost,marked_empty hH]

theorem rise_empty (hH : 0 ≤ H) (he : z ∅ = 1) (j : ℕ) :
    Packet.restore t (rise m H U z t j) ∅ = 1 := by
  induction j with
  | zero => simp [rise,Packet.restore,size,he]
  | succ i ih =>
    rw [Packet.restore,rise,lift_empty,bare_empty hH]
    exact ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

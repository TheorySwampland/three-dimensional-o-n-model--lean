module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Layer

/-! Sum the exact average over admissible markings before reading the next ordinary layer. -/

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

def lift (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (t : ℂ) (f : Reading) : Reading :=
  fun T => ∑ c : Draw.Choice m H S T, (Draw.cost c : ℂ)*
    t^(size (Draw.assemble c)-size T)*f (Draw.assemble c)

def pass (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (t : ℂ) (b : Reading)
    (v : Marked) : Reading :=
  fun T => ∑ c : Draw.Choice m H S T, (Draw.cost c : ℂ)*
    t^(size (v.1 ∪ Draw.assemble c)-(size v.1+size T))*b (v.1 ∪ Draw.assemble c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

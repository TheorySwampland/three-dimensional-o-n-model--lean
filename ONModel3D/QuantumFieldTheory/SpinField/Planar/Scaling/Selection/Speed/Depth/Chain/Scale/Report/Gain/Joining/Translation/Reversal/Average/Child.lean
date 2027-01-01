module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Rise

/-! The magnetic history records both the chosen packet and its marks. Vacuum normalization is applied on the full region. -/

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

def child (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (t : ℂ) (z b : Reading)
    (v : Marked) := pass m H S t (markedAt H t z D b) v

def descend (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ) (z : Reading)
    (j : ℕ) (D : Finset (Finset Site)) (b : Reading) (v : Marked) :=
  child m H (labels H U (j+1)) D t (rise m H U z t j) b v

def branches (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) :=
  Draw.eligible m H S S M

def nextMark (m : ℕ) (M : Finset Site) (v : Marked) :=
  (M ∪ Draw.output m v.2).image (Block.index 0 m)

def remainder (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site) (v : Marked) :=
  distant (lattice H) (labels H U (j+1)) (M ∪ Draw.output m v.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Lift

/-! Keep the physical intermediate table after subtracting the common scalar on its entire region. -/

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

def rise (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) : ℕ → Reading
  | 0 => z
  | i+1 => lift m H (labels H U (i+1)) t (bare H t (rise m H U z t i))

def scalar (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) (j : ℕ) :=
  pressure t (gas H (rise m H U z t j)) (U (j+1))

def partition (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (z : Reading) (t : ℂ) (j : ℕ) :=
  Packet.total H (labels H U (j+1)) (Packet.restore t (rise m H U z t j))

def Legal (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (z : Reading) (t : ℂ) :=
  ∀ j < N, Regular t (gas H (rise m H U z t j)) (U (j+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

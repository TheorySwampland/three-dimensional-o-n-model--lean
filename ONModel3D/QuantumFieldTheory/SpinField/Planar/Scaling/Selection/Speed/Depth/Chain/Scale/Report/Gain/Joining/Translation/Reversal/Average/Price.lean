module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Unpriced

/-! The cost of the final ordinary table is measured after averaging the independent anchor choices. -/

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

structure End (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (z : Reading)
    (t : ℂ) (cost : Finset Site → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ cost X
  small : ∑ X ∈ labels H U (N+1), exp (c*N)*cost X ≤ Real.log (3/2)
  bound : ∀ T ∈ packets H (labels H U (N+1)), T ≠ ∅ →
    ‖Packet.restore t (rise m H U z t N) T‖ ≤ ∏ X ∈ T, cost X

def Unpriced (m : ℕ) (H : ℝ) (U : ℕ → Finset Site)
    (g : Finset Site → ℂ) (t : ℂ) (L D₀ : ℝ) (j : ℕ) :=
  ∀ T ∈ packets H (labels H U (j+1)), T ≠ ∅ →
    ‖rise m H U (read g) t j T‖ ≤ ∏ X ∈ T, ‖feeAt L D₀ (j+1) X‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.RegionSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Slot
import Mathlib.Tactic.Ring

/-! Express every measured component in physical units by summing its actual signed slots on the common phase orbit. The spin response is applied to the input at the absolute clock of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network
open Network.Flow (Frame Wide Hulled Rooted Tuning)
open Chart.Phase (along)
open Touch.Halo (slot)
open Time (Timed)
open scoped Classical _root_.Ring

variable {κ : Type} {F : Frame κ} {o : F.Tables} {P : Type} [MeasurableSpace P]
    {τ : ℝ} {r : ℕ} {a : P × Fin r → ℝ} {Y : F.Quantity o (P × Fin r)}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

def action (h : Timed F τ a Y) (T : F.Tables) (α : Wide) (M : M₀) (p : P) (x : G₀) : ℝ :=
  ∑' n : ℤ, ∑ i, along M n x i * slot h T α n (p,i)

def Traces (h : Timed F τ a Y) (T : F.Tables) (α : Wide) (M : M₀) (p : P) (x : G₀) (z : ℝ) :=
  HasSum (fun n : ℤ => ∑ i, along M n x i * slot h T α n (p,i)) z

theorem Traces.eq {h : Timed F τ a Y} {T : F.Tables} {α : Wide} {M : M₀}
    {p : P} {x : G₀} {z : ℝ} (ht : Traces h T α M p x z) :
    action h T α M p x = z := HasSum.tsum_eq ht

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {V : Flow.Family → ℝ} {α u : Wide}

def periodAction (s : F.Solvable ι N r o V) (α u : Wide) (z : Table.Map F.Tone) : M₀ :=
  1 + Boundary.phase s α u (F.put o α.width z)

def physical (s : F.Solvable ι N r o V) (α u : Wide) (h : Timed F τ a Y)
    (z : Table.Map F.Tone) (p : ℤ × P) (x : G₀) : ℝ :=
  let M := periodAction s α u z
  action h (F.put o α.width z) α M p.2 (along M p.1 x)

def onHull (F : Frame κ) (α : Wide) (δ : ℝ) (K : Table.Map F.Tone → ℤ × Hulled → (G₀) → ℝ)
    (z : Table.Map F.Tone) (p : ℤ × Hulled) (x : G₀) :=
  Term.weight F α δ p.2 * K z p x

def onHeavy (F : Frame κ) (α : Wide) (δ : ℝ) (K : Table.Map F.Tone → ℤ × Hulled → (G₀) → ℝ)
    (z : Table.Map F.Tone) (p : ℤ × Hulled) (x : G₀) :=
  (Term.weight F α δ p.2 / Flow.expense F.ratio.val p.2.1.2) * K z p x

def onRoot (F : Frame κ) (α : Wide) (δ : ℝ) (K : Table.Map F.Tone → ℤ × Rooted → (G₀) → ℝ)
    (z : Table.Map F.Tone) (p : ℤ × Rooted) (x : G₀) :=
  (Real.exp (-(δ*Time.rootHeight F p.2)) / F.diagram.level α (Frame.rooted p.2)) * K z p x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive
end

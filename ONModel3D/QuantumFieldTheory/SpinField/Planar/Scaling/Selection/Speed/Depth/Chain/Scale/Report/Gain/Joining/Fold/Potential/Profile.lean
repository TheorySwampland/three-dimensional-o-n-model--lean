module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Traced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Setup

/-! Keep the original physical observations and the common background as named projections of a single witness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


open Critical
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Selection.Letter.Packet.Field (Model)
open Actual.Bridge (TracedAdmits TracedData level)

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m L : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {ν : ProbabilityMeasure Ω}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Layers A}
    {R S a : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096


structure Profile (v : Model Q Δ m A) (g : Filter ℕ) (w : ℕ → ℝ) (Z : ℕ → Letters A)
    (D : Detector A X) (hκ : 0 < κ) (r : Route A (Recovery.Letter.Word A m)) (f : ℕ → Layers A)
    (S : ℕ → ℕ) (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) where
  ν : ProbabilityMeasure Ω
  state : IsFreeBoundaryState betaChi ν
  ε : ℝ
  δ : ℝ
  L : ℕ
  W : Physical.System ν v g Z D ε L
  R : ℕ → ℕ
  a : ℕ → ℕ
  hz : ∀ i, Lower (Z i) κ
  hh : ∀ i, Homogeneous (Z i)
  geometry : Geometry.Chosen ν v.interior ε κ (max L (level state)) g w Z W.N R S a
  admits : TracedAdmits ν ε δ
  away : (0:Site) ∉ v.K.cell
  positive : 0 < m
  axis : Chain.Scale.Report.Gain.Joining.Passage.Sampling v.K v.q g w κ Z
  compare : ∀ μ : Schedule, ComparisonData ν v.interior v.U.letter r v.q g Z D ε δ hκ μ w f
  u : ∀ n, Sampling X (n+1)
  b : Solvers (fun s => chain Z (a s)) S X
  ρ : ℝ
  Y : Fields X (fun s => chain Z (a s))
  F : Laws A X S
  series : Actual.Jet.Series g R v.U.letter v.interior hκ
    (q := fun s => chain Z (a s)) (fun s i => hz (a s+(i+1)))
    (fun s i => hh (a s+(i+1))) D W.sites geometry.floor u b ρ Y F
  row : χ = Actual.Jet.row R F

theorem profile (ht : TracedData v g w Z D hκ r f S χ) :
    Nonempty (Profile v g w Z D hκ r f S χ) := by
  obtain ⟨ν,hν,ε,δ,L,W,R,a,hz,hh,hwide,had,ho,hm,axis,hd,u,b,ρ,Y,F,hs,hχ⟩ := ht
  exact ⟨ν,hν,ε,δ,L,W,R,a,hz,hh,hwide,had,ho,hm,axis,hd,u,b,ρ,Y,F,hs,hχ⟩

namespace Profile

variable (p : Profile v g w Z D hκ r f S χ)

abbrev q (s : ℕ) := chain Z (p.a s)

theorem lower (s i : ℕ) : Lower (p.q s i) κ := p.hz _

theorem homogeneous (s i : ℕ) : Homogeneous (p.q s i) := p.hh _

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end

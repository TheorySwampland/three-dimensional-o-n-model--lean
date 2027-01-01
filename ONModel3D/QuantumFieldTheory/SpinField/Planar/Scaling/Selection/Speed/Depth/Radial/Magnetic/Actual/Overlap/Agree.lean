module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Result

/-! Adjacent charts agree after substitution at every requested order and
on every cylinder in the prescribed observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference MeasureTheory Asymptotics NonGaussian
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Meet (PositiveScale window)
open Recovery.Letter (Word)
open Actual.Update (Layers)
open Jet (Fields Laws Solvers)
open Word.Arm (Sampling)
open Selection.Letter.Packet.Field (Model)
open Ancestor.Shift.Scale (Rapid radius)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {m L : ℕ} {ν : ProbabilityMeasure Ω} {ε κ δ : ℝ} {l g : Filter ℕ}
    {α y w : ℕ → ℝ} {R S a j : ℕ → ℕ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {μ : Schedule}
    {D : Detector A X} {hκ : 0 < κ} {f : ℕ → Layers A}
    {Q : FieldLaw 2} {Δ : ℝ} {V : Model Q Δ m A}
    {u : ∀ t, Sampling X (t+1)} {b : Solvers (fun i => chain Z (a i)) S X}
    {ρ : ℝ} {Y : Fields X (fun i => chain Z (a i))} {F : Laws A X S}
    (hν : IsFreeBoundaryState betaChi ν) (W : Physical.System ν V g Z D ε L)
    (h : Geometry.Chosen ν V.interior ε κ L g w Z W.N R S a)
    (hz : ∀ i, Lower (Z i) κ) (hh : ∀ i, Homogeneous (Z i))
    (had : Bridge.TracedAdmits ν ε δ)
    (hd : ComparisonData ν V.interior V.U.letter r V.q g Z D ε δ hκ μ w f)
    (z : Jet.Series g R V.U.letter V.interior hκ (q := fun i => chain Z (a i))
      (fun s t => hz (a s+(t+1))) (fun s t => hh (a s+(t+1)))
      D W.sites h.floor u b ρ Y F)
    (hv : Lower V.q κ) (ho : (0:Site) ∉ V.K.cell) (hm : 0 < m)

include hν W h hz hh had hd z hv ho hm

set_option maxHeartbeats 1800000 in
theorem agrees (hj : Tendsto j l g) (hj' : Tendsto (Neighbor.next j) l g)
    (ha : PositiveScale l α)
    (hr : window α =o[l] fun s => (R (j s):ℝ))
    (hr' : window α =o[l] fun s => (R (Neighbor.next j s):ℝ)) :
    Agrees l α j D R F := by
  obtain ⟨y,hy,hp,hr₁,hr₂⟩ := Interpolation.scale
    (U := R ∘ j) (V := R ∘ Neighbor.next j) ha hr hr'
  exact Interpolation.result ha hy hp
    (observation hν W h hz hh had hd z hv ho hm hj hj' ha hy hp hr₁ hr₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Traced

/-! Recover step and symmetry information along either translated slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor

open Filter Reference MeasureTheory Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Residual (slice slot after)
open scoped Classical

local notation "Time" => ℕ × ℤ
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m N L : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure Ω} {ε κ δ η : ℝ} {l g : Filter ℕ}
    {y w : ℕ → ℝ} {R S a j : ℕ → ℕ} {Z : ℕ → Letters A}
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric)
open Actual.Update (Layers)
open Jet (Fields Laws Solvers)
open Word.Arm (Sampling)

variable [Nonempty A] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : Route A (Word A m)} {β : Group3 →* Equiv.Perm A} {μ : Schedule}
    {D : Detector A X} {hκ : 0 < κ} {f : ℕ → Layers A} {v : Letters A}
    {n : ℕ} {x : ℕ → X}

theorem setting (h : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hh : ∀ i, Homogeneous (Z i))
    (hd : ComparisonData ν hc β r v g Z D ε δ hκ μ w f)
    (hj : Tendsto j l g) (hj' : Tendsto (next j) l g) (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ))
    (hr' : window y =o[l] fun s => (R (next j s):ℝ)) :
    Setting ν δ hc β l y (index Z (next j)) (panel S j) := by
  refine ⟨hy,hd.respects,?_,common h hj hj' hy hr hr'⟩
  intro η hη B _
  obtain ⟨d,_,D',_,ha⟩ := hd.backing.stage 1 le_rfl
  have he := Jet.steps h hh hd.backing.coarse hη
  have hw := Residual.time_limit l y B
  filter_upwards [Residual.inside hy hr' B,hw.eventually (hj'.eventually he),
    hw.eventually (hj'.eventually (h.spans _ ha)),hw.eventually (hj'.eventually h.positions)]
    with i hi hs ht hp
  have h₀ := hi.eq
  have e : index Z (next j) i = chain Z (a (next j i.1)) (slot R (next j) i) := by
    apply congrArg Z
    unfold move
    omega
  have e' : index Z (next j) (after i) = chain Z (a (next j i.1)) (slot R (next j) i + 1) := by
    apply congrArg Z
    unfold move after
    simp only
    omega
  rw [e,e']
  have h₁ := hi.upper
  have ha' := ht (slot R (next j) i + 1) (by omega)
  exact ⟨hs _ h₁,ha'.base.symmetric,by simpa only [chain,Nat.add_assoc] using ha'.top.symmetric⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Neighbor
end

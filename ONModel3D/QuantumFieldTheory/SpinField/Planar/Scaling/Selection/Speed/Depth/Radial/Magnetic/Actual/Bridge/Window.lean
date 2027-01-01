module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Position
import Mathlib.Tactic.Linarith

/-! Place the interior sweep on each recentered interval chosen
from the common trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Residual (view atOffset unitScale unit_positive unit_length unit_power remap)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}

variable (h : Linked l w n K v κ D P (layers Z))
    (i : Position l (size D P (layers Z) w n))

local notation "α" => size D P (layers Z) w n
local notation "y" => unitScale (size D P (layers Z) w n)
local notation "j" => fun s => move (i.val s) s

include h in
omit [Nonempty A] in
theorem route (hc' : Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w)
    (hz : ∀ t, Lower (Z t) κ) (hh : ∀ t, Homogeneous (Z t)) :
    Inset.RouteTo ν hc κ ε L g Z l y (view i.val (layers Z)) (S ∘ j) := by
  have ht := unit_length h.positive h.length
  have hj := hc'.shift hl hw ht (remap h.positive i)
  refine ⟨hz,hh,fun T => ?_⟩
  obtain ⟨ha,hw',he⟩ := hc'.descend hl hw (unit_positive h.positive) ht (remap h.positive i) T
  refine ⟨Geometry.inset a R j (depth y T),ha,hw',?_⟩
  filter_upwards [he,hj.eventually hc'.large] with s hs hx
  constructor
  · refine (Real.exp_le_exp.mpr ?_).trans hx.2.2
    have ht := hs.1
    change 8*depth y T s+8 ≤ R (move (i.val s) s) at ht
    change (depth y T s:ℝ) ≤ 2*(R (move (i.val s) s):ℝ)
    exact_mod_cast (show depth y T s ≤ 2*R (move (i.val s) s) by omega)
  intro u hu
  exact congrArg Z (hs.2 u hu).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end

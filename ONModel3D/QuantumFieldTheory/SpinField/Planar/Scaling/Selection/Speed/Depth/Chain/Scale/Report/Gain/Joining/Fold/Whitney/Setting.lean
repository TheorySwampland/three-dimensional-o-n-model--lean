module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Panel

/-! Physical steps and both symmetry identities hold on a moving strip on either visit, without a new choice of observation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Joining.Passage (ComparisonData)
open Actual.Residual (slice after view atOffset slot unitScale)
open Actual.Inset (RouteTo)
open Actual.Overlap (Setting Wide)
open Actual.Update (Layers)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n N L : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {r : Route A (Recovery.Letter.Word A m)} {μ : Schedule}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {y w : ℕ → ℝ}
    {S S' R a j j' : ℕ → ℕ} {Z : ℕ → Letters A} {v : Letters A}
    {p q : Time → Letters A} {f : ℕ → Layers A} {D : Detector A X} {x : ℕ → X}

theorem setting (h : Actual.Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hh : ∀ i, Homogeneous (Z i))
    (hd : ComparisonData ν hc β r v g Z D ε δ hκ μ w f)
    (t : occurrence l g y R j q (fun s => chain Z (a s))) (hS : Wide l y S') :
    Setting ν δ hc β l y q S' := by
  unfold occurrence at t
  refine ⟨t.scale,hd.respects,?_,hS⟩
  intro η hη B hB
  obtain ⟨d,_,D',_,ha⟩ := hd.backing.stage 1 le_rfl
  have he := Actual.Jet.steps h hh hd.backing.coarse hη
  have hw := Actual.Residual.time_limit l y B
  filter_upwards [t.interior B,t.letters B hB,t.following B hB,
    hw.eventually (t.tends.eventually he),hw.eventually (t.tends.eventually (h.spans _ ha))]
    with i hi h₁ h₂ hs ht
  rw [h₁,h₂]
  have h₃ := hi.upper
  have ha' := ht (slot R j i + 1) (by omega)
  exact ⟨hs _ h₃,ha'.base.symmetric,by simpa only [chain,Nat.add_assoc] using ha'.top.symmetric⟩

local notation "P" => (fun s => layers Z (s+1))
local notation "Q" => layers Z
local notation "α" => Actual.size D (fun s => layers Z (s+1)) (layers Z) w n
local notation "y₀" => unitScale (Actual.size D (fun s => layers Z (s+1)) (layers Z) w n)

variable (h : Actual.Linked l w n K v κ D (fun s => layers Z (s+1)) (layers Z))
    (i : Position l (Actual.size D (fun s => layers Z (s+1)) (layers Z) w n))

include h in
omit [Nonempty A] in
theorem route (u : Actual.Geometry.Chosen ν hc ε κ L g w Z N R S a)
    (hl : l ≤ g) (hw : PositiveScale g w)
    (hz : ∀ t, Lower (Z t) κ) (hh : ∀ t, Homogeneous (Z t)) :
    RouteTo ν hc κ ε L g Z l y₀ (view i.val Q) (smaller S (now i.val) (thenAt i.val)) := by
  rw [← next_time_eq]
  exact cut_route (Actual.Bridge.route h i u hl hw hz hh)
    (Actual.Bridge.route h (i.next h.positive) u hl hw hz hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end

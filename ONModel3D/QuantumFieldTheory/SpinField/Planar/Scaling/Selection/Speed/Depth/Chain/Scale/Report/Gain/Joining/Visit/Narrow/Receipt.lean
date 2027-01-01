module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Join

/-! The common part of both readings uses the source trajectory, its
signed moments and the actual replacement estimates at precisely the
same detector scale. Only the target law and its endpoint vary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Linked

open Filter Reference Meet Critical
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Chain.Scale.Report (gap)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Letter.Packet.Field (Model)
open Recovery.Letter
open Magnetic.Word
open scoped Classical

variable {A X ι : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame ι} {b : Book ι}
    {m n g : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {V : Model Q Δ m (A × Tag.Bits)}
    {l : Filter ℕ} {w J : ℕ → ℝ} {T : ℕ → ℕ}
    {D : Detector (A × Tag.Bits) X} {κ : ℝ} {u : Letters (A × Tag.Bits)}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)} {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {ν : State} {α H M β ε C₀ C₁ C₂ C₃ C₄ K c₀ B L c B' L' c' : ℝ}

local notation "P" => Meet.Weight.threshold w J
local notation "N" => Meet.Weight.actual w J
local notation "Y" => fun j => Survey.shell m g (Survey.thickness 4 j)
local notation "W" => Profile.sample (Survey.sample V g 4) U

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 4096 in
theorem graph_reports
    (hm : 1 ≤ m) (hJ : Common l w J) (hn : Magnetic.Word.Trace.Narrow l N T)
    (hF : F.period = (width m:ℝ)) (hτ : b.unit.val ≤ 1)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hr : Magnetic.Word.Geometry.Margin ε b.inner b.outer) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (hu : ∀ s i S, Profile.base ∘ Profile.test (S := S) U s i = Meet.Mixing.mean (q s i) S)
    (hν : Growth ν α H) (hM : 0 ≤ M)
    (hs : Contact.Sources ν V.K g (Seed.mark V) V.U.letter q l F b P N ε C₁ M)
    (he : Contact.Expenses V.K Y (Seed.mark V) q U l F b P N ε C₂)
    (hQ : Contact.Endpoints V.K Y (Seed.mark V) q l F b P N R ε C₃ B L c)
    (hb : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c)
    (ho : Contact.Ordinary l F b P N W R ε C₀ K c₀)
    (hsrc : Magnetic.Word.Trace.Source l T V.K q U)
    (h : Linked l w n V.K u κ D p q) (ht : Magnetic.Word.Trace.Target l T V.K p)
    (hv : Drift.Variation l (size D p q w n) D p q U)
    (hP : Exchange.Endpoint V.K Y (Seed.mark V) p l F b (size D p q w n) N Z β ε C₄ B' L' c')
    (hb' : 1 ≤ B') (hL' : 0 ≤ L') (hc' : 0 < c') :
    Contact.Reports l (fun s => gap D p q s 0) (size D p q w n) F b.base β b.inner b.outer
      (Short.read b.unit b.base b.left b.right W) Z := by
  obtain ⟨hroom,hy⟩ := h.graph_room hJ
  have ht' := hsrc.trial ht hn hm V.interior h.positive hroom.interior hy hv
  have hw := Exchange.reports (ζ := (entry V.system V.W 0 0)⁻¹) hF V.interior hτ hr.positive hg hε h.positive hy hroom hu ht'
    hν hM hs he hQ hb hL hc hP hb' hL' hc'
  exact hw.reports h.positive hy hroom ho hA hB hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Linked

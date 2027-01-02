module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Trial
import Mathlib.Tactic.Abel

/-! Mount the actual two trials at their respective detector arguments. Retain their physical potentials for subsequent testing with an insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    (C : Calibration hν ε δ M st l w Z hκ r f)

open Meet.Trajectory (Position)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers valid_along)
open Actual.Residual (view unitScale)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

variable (μ : Schedule) (i : Position l (Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1))

local notation "j₀" => now i.val
local notation "j₁" => thenAt i.val
local notation "S₀" => smaller C.S (now i.val) (thenAt i.val)
local notation "P₁" => view i.val (fun s => layers Z (s+1))
local notation "Q₁" => view i.val (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now i.val s))
  (C.geometry.floor (thenAt i.val s)))

open Finset
open Actual.Overlap (Trial)
open Actual.Overlap.Neighbor (reset)
open Actual.Placement (field)
open Actual.Reverse (center lift)
local notation "π₀" => (fun s => min_le_left (C.S (now i.val s)) (C.S (thenAt i.val s)))
local notation "π₁" => (fun s => min_le_right (C.S (now i.val s)) (C.S (thenAt i.val s)))
local notation "h₀" => (fun s t => C.hz (C.a s+(t+1)))

variable (n : ℕ) (x : ℕ → Modes V)

def addGap {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (D : Detector A X) (Z : ℕ → Letters A) (i : ℕ → ℤ)
    (x : ℕ → X) (s : ℕ) :=
  (D.read (layers Z (s+1) (i s)) - D.read (layers Z s (i s))) + x s

local notation "x₀" => addGap D₀ Z i.val x

abbrev earlierField :=
  field hκ h₀ C.Y C.R j₀ y₀ (reset y₀ x₀) n

abbrev laterField :=
  field hκ h₀ C.Y C.R j₁ y₀ (reset y₀ x) n

abbrev earlierRow :=
  trialRow (S' := S₀) C.F C.R j₀ y₀ x₀ n π₀

abbrev laterRow :=
  trialRow (S' := S₀) C.F C.R j₁ y₀ x n π₁

theorem mount (hx : ∀ᶠ s in l, ‖x s‖ ≤ y₀ s^8)
    (hy : ∀ᶠ s in l, ‖x₀ s‖ ≤ y₀ s^8) (hn : 0 < n) :
    (∃ T, Trial V.interior V.U.letter hκ l y₀ (q := Q₁) (fun _ => C.hz _) (fun _ => C.hh _)
      S₀ (earlierField C i n x) (earlierRow C i n x) T n) ∧
    (∃ T, Trial V.interior V.U.letter hκ l y₀ (q := P₁) (fun _ => C.hz _) (fun _ => C.hh _)
      S₀ (laterField C i n x) (laterRow C i n x) T n) := by
  obtain ⟨η,_,_,_,hη,_,_,_,hp,_⟩ := C.traced.strong.admits.1
  obtain ⟨h₁,h₂⟩ := both_settings C i
  exact ⟨install C.series (present C i) h₁ hp hη (C.steps hη) π₀ hy hn
      (fun _ => C.hz _) (fun _ => C.hh _),
    install C.series (upcoming C i) h₂ hp hη (C.steps hη) π₁ hx hn
      (fun _ => C.hz _) (fun _ => C.hh _)⟩

theorem central (hn : 0 < n) :
    ∀ᶠ s in l,
      center D₀ C.W.sites (Sₙ s) (earlierRow C i n x (s,0)) =
        center D₀ C.W.sites (Sₙ s) (laterRow C i n x (s,0)) +
          (D₀).read (P₁ (s,0)) - (D₀).read (Q₁ (s,0)) := by
  filter_upwards [exact_row C.series (present C i) π₀ Sₙ x₀ hn,
    exact_row C.series (upcoming C i) π₁ Sₙ x hn] with s hs ht
  refine hs.1.trans (Eq.trans ?_ (congrArg (fun u => u + (D₀).read (P₁ (s,0)) -
    (D₀).read (Q₁ (s,0))) ht.1.symm))
  simp only [addGap,view,Actual.Residual.atOffset,add_zero]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end

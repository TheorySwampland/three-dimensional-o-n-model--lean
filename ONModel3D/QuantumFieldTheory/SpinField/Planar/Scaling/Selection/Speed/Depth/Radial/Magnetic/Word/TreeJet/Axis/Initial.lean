module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the measured panel on the exact unmodified gate, with no change of the retained inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Tip" => Meet.Terminal.rule («K» := K) H

open Meet.Weight (threshold actual start)
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty A] {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B : ℕ} {ζ η α : ℝ} {R₀ : Spacing}
open Magnetic.Word.Contact (Words marks Realization Restoring)
open Magnetic.Word.Geometry (scene Ready)
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

open Network.Eliminate (low sampleMesh)
variable {b₀ M C₀ τ₀ : ℝ} {Q₀ : FieldLaw 2}
    [FiniteDimensional ℝ (low Q₀ b.base b₀)] (E : OrthonormalBasis κ ℝ (low Q₀ b.base b₀))
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
local notation "V₀" => fun n i => U (Depth.move i (n+a))
local notation "T₀" => fun j => Survey.panel K (Y j) mark

set_option maxHeartbeats 1800000 in
theorem initial (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Target.Setup hν η) (hη : ε ≤ η)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R₀.val ≤ 1) (hRA : 2 ≤ R₀.val * F.protect) (hb : b.hi < R₀.val)
    (hτ : b.unit.val ≤ 1)
    (he : ∀ s n S, Profile.base ∘ Profile.test Z s n (S := S) = mean (V₀ s n) S) :
    ∃ C ≥ (1:ℝ), ∃ A₀ ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ n in l,
    ∀ y : F.Tone, F.size y ≤ Meet.Weight.threshold w N n →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size y)) (actual w N n),
    ∀ {n₀ : ℕ} (hr : Core hν b E R₀ B (time₀ (n+a)) y M C₀ τ₀ n₀), ∀ x : X,
      Contact.Initial b y α j hr.realization
        (Contact.probe b (Profile.sample T₀ Z) n j y x) A₀ (exp (-c*j)) := by
  obtain ⟨C,hC,A₀,h₁,V,h₂,c,hc,hpass⟩ :=
    Target.measured L u hf hs hη hm hG hα hGα hw hN hl hP hζ a hA hB hF hR hRA hb hτ
  refine ⟨C,hC,Survey.allowance A₀ V,?_,c,hc,?_⟩
  · exact le_trans (by linarith only [h₁]) (Survey.enough h₁ h₂)
  filter_upwards [hpass] with n hn y hy j hj n₀ hr x
  have hrest : Restoring K Y mark V₀ b y n j hr.realization α A₀ V c := hn y hy j hj
  exact hrest.initial h₁ h₂ hc he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis
end

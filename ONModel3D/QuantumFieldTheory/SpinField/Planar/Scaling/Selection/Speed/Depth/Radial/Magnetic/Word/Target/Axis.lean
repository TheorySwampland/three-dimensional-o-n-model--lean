module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Endpoints

/-! The two physical readings differ by one integer on the same visit clock. No new visit or torque variable is introduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)
open scoped Classical Topology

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
variable {κ : Type} {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B : ℕ} {ζ η α : ℝ} {R₀ : Spacing}

open Magnetic.Word.Contact (Words marks Realization Restoring)
open Magnetic.Word.Geometry (scene Ready)
open Finset Real
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

open Network.Eliminate (low sampleMesh)
variable [Nonempty A] [Fintype κ] [DecidableEq κ]
    {p : RealTest} {Q₀ : FieldLaw 2} {V : Set (FieldLaw 2)}
    {b₀ M C₀ τ₀ β : ℝ} {Γ : ℝ → ℝ}
    [FiniteDimensional ℝ (low Q₀ b.base b₀)]
    (E : OrthonormalBasis κ ℝ (low Q₀ b.base b₀))

local notation "axis₀" => Chain.axis ν S p Q₀ m L

set_option maxHeartbeats 1350000 in
theorem on_axis (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Setup hν η) (hη : ε ≤ η)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale axis₀ w) (hN : Common axis₀ w N)
    (hP : ∀ᶠ n in axis₀, P n) (hζ : 0 < ζ) (s : ℕ)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R₀.val ≤ 1) (hRA : 2 ≤ R₀.val * F.protect) (hb : b.hi < R₀.val)
    (hτ : b.unit.val ≤ 1) (hp : p ≠ 0) (hβ : 0 < β)
    (hΓ : Envelope Γ (log (width m))) (hv : ∀ i, Bound Γ β (measurement ν S p i ∘ spacing))
    (hM : 0 ≤ M) (hC : 0 ≤ C₀) (hV : V ∈ 𝓝 Q₀)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R₀ i) ∈ V →
      Network.Height.Effective E ν M C₀ τ₀ B i (Short.inner hν R₀ b.unit b.base b.left i)
        (Short.outer hν R₀ b.unit b.base b.right i)) :
    ∃ C ≥ (1:ℝ), ∃ U₁ ≥ (1:ℝ), ∃ V₁ ≥ (0:ℝ), ∃ c > (0:ℝ),
      Contact.Endpoints K Y mark (fun n i => U (Depth.move i (n+s))) axis₀ F b
        (Meet.Weight.threshold w N) (actual w N)
        (fun n => Contact.reading hν b E R₀ B F (time₀ (n+s))) α C U₁ V₁ c := by
  have hr := shifted hν b E R₀ s hS hp (log_pos (F.period_gt.trans_eq hm)) hβ hΓ hv
    hw hN hA hB hF hR hRA hb hM hC hV hE
  exact endpoints L u hf hs hη hm hG hα hGα hw hN inf_le_left hP hζ s hA hB hF hR hRA hb hτ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end

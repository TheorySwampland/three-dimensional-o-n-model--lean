module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Priced

/-! The true signed program and all of its ordinary physical factors share an endpoint estimate, with a single shift for the entire observation. -/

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

variable [Nonempty A] [Fintype κ] [DecidableEq κ]
    {value : ℕ → F.Tone → ℝ}

set_option maxHeartbeats 1350000 in
theorem endpoints (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Setup hν η) (hη : ε ≤ η)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ) (s : ℕ)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R₀.val ≤ 1) (hRA : 2 ≤ R₀.val * F.protect) (hb : b.hi < R₀.val)
    (hτ : b.unit.val ≤ 1)
    (hv : ∀ᶠ n in l, ∀ y : F.Tone, F.size y ≤ Meet.Weight.threshold w N n →
      ∃ r : Realization b y, r.value = value n y ∧
        r.point = Short.raw hν b.unit R₀ (time₀ (n+s)) B (scene y)) :
    ∃ C ≥ (1:ℝ), ∃ U₁ ≥ (1:ℝ), ∃ V ≥ (0:ℝ), ∃ c > (0:ℝ),
      Contact.Endpoints K Y mark (fun n i => U (Depth.move i (n+s))) l F b
        (Meet.Weight.threshold w N) (actual w N) value α C U₁ V c := by
  obtain ⟨C,hC,U₁,hU,V,hV,c,hc,h⟩ :=
    measured L u hf hs hη hm hG hα hGα hw hN hl hP hζ s hA hB hF hR hRA hb hτ
  refine ⟨C,hC,U₁,hU,V,hV,c,hc,?_⟩
  filter_upwards [hv,h] with n hn h₁ y hy
  obtain ⟨v,he,hv⟩ := hn y hy
  refine ⟨v,he,?_⟩
  intro j hj x hx
  rw [hv]
  exact h₁ y hy j hj x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Threshold
import Mathlib.Tactic.Linarith

/-! On the long template, the actual endpoint and the tree estimate
can use the very same wall realization, at either end of a restart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Filter Network Real Stress
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open NonGaussian Radial.Magnetic.Word
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

attribute [local instance] Template.book_finite

variable {Q : FieldLaw 2} {Δ A₀ : ℝ} {R₀ : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r₀ j : ℕ}
    {sp : Flow.Spectrum Q Δ} {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {y : OrthonormalBasis (Fin r₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c : κ → Label (R₀.val/32) (R₀.val/16) →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {β M C₀ δ₀ : ℝ} {w J : ℕ → ℝ}
    {Γ : ℝ → ℝ}

variable {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [DecidableEq κ]
    {q r m L G : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t ζ η α : ℝ} {g : I → RealTest}
    {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) I → ℝ) → Law (A × Tag.Bits)}
    (T : Template sp E u y R₀ A₀ (width m) j c d₀)

local notation "P" => Chain.accepted ν g m z t L
local notation "K" => Lookup.channel ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Y" => fun k => Survey.shell m G (Survey.thickness 4 k)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "l" => Chain.axis ν S p Q m L
local notation "clock" => time (log (width L)) (log (width m))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Template.endpoints (hr : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Target.Setup hν η) (hη : ε ≤ η)
    (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hJ : Common l w J)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ)
    (hwall : Wall hν S p sp R₀ E c d₀ A₀ M C₀ δ₀ (width m ^ j))
    (hspan : 2 ≤ R₀.val*A₀) (hτ : T.book.unit.val ≤ 1)
    (hp : p ≠ 0) (hβ : 0 < β) (hΓ : Envelope Γ (log (width m)))
    (hv : ∀ i, Bound Γ β (measurement ν S p i ∘ spacing)) (s : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ L₀ ≥ (0:ℝ), ∃ c₀ > (0:ℝ),
      Contact.Endpoints K Y mark (fun n i => U (Depth.move i (n+s))) l T.frame T.book
        (Meet.Weight.threshold w J) (Meet.Weight.actual w J)
        (fun n => Contact.reading hν T.book E R₀ (width m ^ j) T.frame (clock (n+s))) α C B L₀ c₀ := by
  have hA : 32 ≤ T.frame.protect := by rw [T.protect]; linarith only [hwall.ready.protect]
  have hB : T.frame.protect^2 < ((width m ^ j : ℕ):ℝ) := by rw [T.protect]; exact hwall.ready.ratio
  have hR : R₀.val ≤ 1 := by linarith only [T.small]
  have h₁ : 2 ≤ R₀.val*T.frame.protect := by rwa [T.protect]
  have hb : T.book.hi < R₀.val := by
    change R₀.val/16 < R₀.val
    linarith only [show 0 < R₀.val from R₀.property]
  have hℓ := log_pos (T.frame.period_gt.trans_eq T.period)
  refine Target.endpoints L hr hf hs hη T.period hG hα hGα hw hJ inf_le_left hP hζ s
    hA hB T.ratio hR h₁ hb hτ ?_
  filter_upwards [T.cores hwall hspan hS hp hℓ hβ hΓ hv hw hJ s 0] with n hn t ht
  exact ⟨(hn t ht).realization,(hn t ht).reading,(hn t ht).point⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

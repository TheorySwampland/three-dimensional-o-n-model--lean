module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Model

/-! The measured and restarted endpoints have one comparison threshold.
Both use the actual model's marker, channel and permutation action. -/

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

open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Letter.Packet.Field (Model)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [DecidableEq κ]
    {q r m L G N : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ τ₀ freq t η α : ℝ} {g : ↥(box N) → RealTest}
    {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {a₀ : Spacing} {v : Model Q Δ m (A × Tag.Bits)}
    (T : Template sp E u y R₀ A₀ (width m) j c d₀)

local notation "z" => ((width m:ℝ)^Δ)
local notation "P" => Chain.accepted ν g m z t L
local notation "K" => Lookup.channel ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Y" => fun k => Survey.shell m G (Survey.thickness 4 k)
local notation "l" => Chain.axis ν S p Q m L
local notation "clock" => time (log (width L)) (log (width m))

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 6144 in
set_option synthInstance.maxSize 1024 in
theorem Template.paired (hr : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hwit : Lookup.Witness hν S p a₀ h ψ freq τ₀ g t D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Target.Setup hν η) (hη : ε ≤ η)
    (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hJ : Common l w J)
    (hP : ∀ᶠ n in l, P n)
    (hwall : Wall hν S p sp R₀ E c d₀ A₀ M C₀ δ₀ (width m ^ j))
    (hspan : 2 ≤ R₀.val*A₀) (hτ : T.book.unit.val ≤ 1)
    (hp : p ≠ 0) (hβ : 0 < β) (hΓ : Envelope Γ (log (width m)))
    (hv : ∀ i, Bound Γ β (measurement ν S p i ∘ spacing)) :
    ∃ C ≥ (1:ℝ), ∃ M₀ ≥ (1:ℝ), ∀ s : ℕ, s ≤ 1 →
      let q := fun n => Report.layers U (n+s)
      Contact.Sources ν v.K G (Seed.mark v) v.U.letter q l T.frame T.book
        (Meet.Weight.threshold w J) (Meet.Weight.actual w J) α C M₀ ∧
      ∃ B ≥ (1:ℝ), ∃ L₀ ≥ (0:ℝ), ∃ c₀ > (0:ℝ),
        Contact.Endpoints v.K Y (Seed.mark v) q l T.frame T.book
          (Meet.Weight.threshold w J) (Meet.Weight.actual w J)
          (fun n => Contact.reading hν T.book E R₀ (width m ^ j) T.frame (clock (n+s))) α C B L₀ c₀ := by
  have hk : Compatible (bits ρ) K := by
    rw [← hwit.action,← hwit.channel]
    intro k
    rw [← v.sites k]
    exact v.U.rule k
  have hz := inv_pos.mpr hp₀
  obtain ⟨C,hC,M₀,hM,hsrc⟩ :=
    Target.sources L hr hf hρ hi hk T.period hG hα hGα hw hJ inf_le_left hP hz hτ
  have he := T.endpoints hr hf hs hη hG hα hGα hw hJ hP hz hwall hspan hτ hp hβ hΓ hv
  obtain ⟨C₁,_,B₁,h₁,L₁,hl₁,c₁,hc₁,he₁⟩ := he 0
  obtain ⟨C₂,_,B₂,h₂,L₂,hl₂,c₂,hc₂,he₂⟩ := he 1
  let C' := max C (max C₁ C₂)
  refine ⟨C',hC.trans (le_max_left ..),M₀,hM,?_⟩
  intro s h₀ q
  rw [hwit.action,hwit.channel]
  refine ⟨(hsrc s h₀).later (le_max_left ..),?_⟩
  rcases Nat.eq_zero_or_pos s with hzero | hpos
  · subst s
    exact ⟨B₁,h₁,L₁,hl₁,c₁,hc₁,he₁.later ((le_max_left ..).trans (le_max_right ..))⟩
  have hone : s = 1 := by omega
  subst s
  exact ⟨B₂,h₂,L₂,hl₂,c₂,hc₂,he₂.later ((le_max_right ..).trans (le_max_right ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

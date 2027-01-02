module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Assembly

/-! Use one actual series, one pair of real endpoint readings and the priced cut tree to supply the scalar factors of both graph observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Network Real Stress
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open NonGaussian Chain.Scale.Cap.Physical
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
open Chain.Scale.Report (layers)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [DecidableEq κ]
    {q r m L G N : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ τ₀ freq t η α : ℝ} {g : ↥(box N) → RealTest}
    {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {a₀ : Spacing} {v : Model Q Δ m (A × Tag.Bits)}
    (T : Template sp E u y R₀ A₀ (width m) j c d₀)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₁ C₂ B₁ B₂ L₁ L₂ μ₁ μ₂ D₁ M₁ H₀ η₀ : ℝ}
    {ρ₁ : Spacing} {a : Arm.Rate}

local notation "z" => ((width m:ℝ)^Δ)
local notation "P" => Chain.accepted ν g m z t L
local notation "U" => Chain.Lookup.letters hν S h ψ freq g m z t D L
local notation "Y" => fun k => Survey.shell m G (Survey.thickness 4 k)
local notation "l" => Chain.axis ν S p Q m L
local notation "clock" => time (log (width L)) (log (width m))
local notation "N₀" => Meet.Weight.actual w J
local notation "J₀" => Meet.Weight.threshold w J
local notation "M₀" => fun n => Contact.reading hν T.book E R₀ (width m ^ j) T.frame (clock n)
local notation "Z" => Profile.sample (Survey.sample v G 4) V

set_option maxHeartbeats 3000000
set_option maxRecDepth 6144
set_option synthInstance.maxSize 1024

theorem factors (hr : Chain.Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hwit : Chain.Lookup.Witness hν S p a₀ h ψ freq τ₀ g t D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Target.Setup hν η) (hη : ε ≤ η)
    (hw : Meet.PositiveScale l w) (hJ : Common l w J)
    (hP : ∀ᶠ n in l, P n)
    (hwall : Wall hν S p sp R₀ E c d₀ A₀ M C₀ δ₀ (width m ^ j))
    (hspan : 2 ≤ R₀.val*A₀)
    (hp : p ≠ 0) (hβ : 0 < β) (hΓ : Envelope Γ (log (width m)))
    (hv : ∀ i, Bound Γ β (measurement ν S p i ∘ spacing))
    (hG : Growth ν η₀ H₀) (hsρ : 64*ρ₁.val ≤ α) (hh : TreeJet.HeightBound hν ρ₁ D₁)
    (hset : TreeJet.Setting ν T.book D₁ M C₀ (((width m^j:ℕ):ℝ)^(-(3+6*δ₀))) a)
    (hgeom : ∀ b₀ ≥ 1, TreeJet.Adjust.Geometry T.frame T.book m G b₀ (width m^j) R₀ ρ₁ α)
    (hap : ε ≤ (TreeJet.Thick.aperture hν).choose)
    (hring : ε ≤ (TreeJet.Transfer.ring hν).choose)
    (hdata : Inputs l N₀ v.K v.U.letter (layers U) V) :
    ∃ C ≥ (1:ℝ), ∃ A ≥ (1:ℝ),
      Contact.Sources ν v.K G (Seed.mark v) v.U.letter (layers U) l T.frame T.book J₀ N₀ α C A ∧
      Contact.Expenses v.K Y (Seed.mark v) (layers U) V l T.frame T.book J₀ N₀ α C ∧
      ∃ B ≥ (1:ℝ), ∃ L₁ ≥ (0:ℝ), ∃ μ > (0:ℝ),
        Contact.Endpoints v.K Y (Seed.mark v) (layers U) l T.frame T.book J₀ N₀ M₀ α C B L₁ μ ∧
        ∃ B' ≥ (1:ℝ), ∃ L' ≥ (0:ℝ), ∃ μ' > (0:ℝ),
          Contact.Endpoints v.K Y (Seed.mark v) (fun i => layers U (i+1))
            l T.frame T.book J₀ N₀ (fun i => M₀ (i+1)) α C B' L' μ' ∧
          ∃ K : ℝ, Contact.Ordinary l T.frame T.book J₀ N₀ Z M₀ α C K μ ∧
            ∃ D' ≥ C, Contact.Factors l T.frame T.book.base T.book.inner T.book.outer J₀ N₀
              (Short.slot T.book.unit T.book.base T.book.left T.book.right Z) M₀ a D' := by
  have hg := hgeom 1 le_rfl
  obtain ⟨C,hC,A,hA,hsrc,he,B,hB,L₁,hL,μ,hμ,hQ,B',hB',L',hL',μ',hμ',hQ'⟩ :=
    priced T hr hwit hp₀ hρ hi hf hs hη hw hJ hP hwall hspan hp hβ hΓ hv hG hg hdata
  have ho := coupled T hr hwit hp₀ hρ hi hf hw hJ hP hg hdata hC he hQ hB hL hμ
  have ht := trees T hr hwit hp₀ hf hs hη hw hJ hP hwall hspan hp hβ hΓ hv
    hsρ hh hset hgeom hap hring hdata he hQ hB hL
  have hp' : 2 ≤ T.frame.protect := (by norm_num : (2:ℝ) ≤ 32).trans hg.protect
  have hr' := hg.large.trans_eq hg.ratio.symm
  exact ⟨C,hC,A,hA,hsrc,he,B,hB,L₁,hL,μ,hμ,hQ,B',hB',L',hL',μ',hμ',hQ',_,ho,
    ho.factors hp' hr' hg.margin (Profile.sample_graded _ _) ht
      (Contact.room hw hJ.nonneg hJ.room).depths⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end

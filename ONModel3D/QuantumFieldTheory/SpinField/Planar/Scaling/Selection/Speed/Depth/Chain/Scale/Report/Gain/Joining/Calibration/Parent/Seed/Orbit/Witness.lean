module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Scheduled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Active.Secured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FieldTest

/-! Retain the enlarged room, protection and chosen minimum cost while arming the same physical channel and trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Precision.Seed.Bare.Rooted.Stable.Spatial (Secured)

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

open Chain.Lookup.Symmetry.Interval.Leg (Evidence)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {p₀ : RealTest}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ ε₁ d₂ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {ξ θ₀ δ₀ τ α γ t₀ η₁ : ℝ} {sp : Spectrum Q Δ}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}


def ArmedFunded (sp : Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (T₁ : Reader (A × Tag.Bits)) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (c₀ : Spacing) (h : Tag.Fits ν ε₀ f R₀ e₀ d₂) (ξ τ t₀ : ℝ)
    (ρ : Group3 →* Equiv.Perm A) (σ : ℝ)
    (s : Chain.Scale.Cap.Physical.Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) (aux : ℕ → Prop) : Prop :=
  ∃ u ∈ Set.Ioo (1/3:ℝ) (1/2), P₀.inner < u ∧ P₀.outer < u ∧
    ∀ M : ℕ, ∀ L ≥ (4096:ℝ), ∀ U ≥ L,
    let p := (M:ℝ)+4
    letI := sp.system.finite p
    let η₀ : Wide := ⟨0,le_rfl,zero_le_one⟩
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    let β := (3:ℕ)^w
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), Experiment.Price.freeBook sp e c ∧ ∀ᶠ j : ℕ in atTop, 6 ≤ j ∧
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp e q s.setup.orthonormalBasis a b L β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3)),
      Fit {t.frame with protect := U} ∧ Room.Margins {t.frame with protect := U} t.tuning ∧
      t.PointRows ∧ t.spacious ∧
      ∀ C₀ : ℝ, ∃ (X : Supply (Fin n) Q Δ p d u η₀)
        (J : Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X),
        X.F.cost = max C₀ (t.gain.a * t.frame.cost) ∧
        X.F.period = (width (tri w) : ℝ) ∧ X.F.long = j ∧ X.F.protect = L ∧
        Fit {X.F with protect := U} ∧ X.F.ends = t.book.ends ∧ Flow.Mark.Orbit.Invariant t.book ℝ ∧
        t.PointRows ∧ t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
        X.N = {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum} ∧
        Shield.Spectator.Free.Prepared hν S p₀ X ∧
        Experiment.Price.Intertwined sp e X ∧ Experiment.Price.Embedded sp X ∧
        BaseTest X ∧ FieldFamily t J W ∧
        ArmedScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) ∧
        ExactScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m)

local notation "HX" => Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ

theorem armed_funded (hs : Δ+4*σ < 3/2) {s : Chain.Scale.Cap.Physical.Stationary v₀}
    {W : Fields s.coordinates (Δ+2*σ)}
    (hh : Secured sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W HX) :
    ArmedFunded sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W HX := by
  obtain ⟨u,hu,hi,ho,h₀⟩ := hh
  refine ⟨u,hu,hi,ho,?_⟩
  intro M L hL U hU p₁ η₀ a b β
  let _ := sp.system.finite p₁
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,hc⟩ := h₀ M L hL U hU
  refine ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨h₆,v,t,hFit,hmargins,hpoint₀,hsp₀,hpay⟩ := hj
  refine ⟨h₆,v,t,hFit,hmargins,hpoint₀,hsp₀,?_⟩
  intro C₀
  obtain ⟨X,J,hco,hpw,hl,hpr,hfit,he,hI,hpoint,hsp,hunit,hN,hx,hint,hfixed,
    hb,hf,h₁,h₂⟩ := hpay C₀
  have hper : X.F.period = (3:ℝ)^w := by
    rw [hpw,width_tri,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨X,J,hco,hpw,hl,hpr,hfit,he,hI,hpoint,hsp,hunit,hN,hx,hint,hfixed,
    hb,hf,?_,h₂⟩
  exact armed_scheduled t J hper hs ho (fun _ ev => Experiment.Price.compatible ev.1) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

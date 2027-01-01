module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Assign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The stationary generator admits one high supply supporting the exterior estimates, the full equivariant schedule and the aligned physical rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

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

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector fixedEigen_finite)

open Chain.Scale.Cap.Physical (Stationary CanChoose)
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


def Reserved (sp : Spectrum Q Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D) (T₁ : Reader (A × Tag.Bits)) (hε : 0 < ε)
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p₀ : RealTest)
    (c₀ : Spacing) (h : Tag.Fits ν ε₀ f R₀ e₀ d₂) (ξ τ t₀ : ℝ)
    (ρ : Group3 →* Equiv.Perm A) (σ : ℝ)
    (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) (aux : ℕ → Prop) : Prop :=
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
        OrbitScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) ∧
        ExactScheduled t J w σ P₀ ρ T₁ hε
          (fun m => aux m ∧ Anchored t J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m)

theorem Generates.reserve (hg : Generates Q Δ σ sp P₀ ρ T₁ hε
    (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ))
    (hc₀ : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hw₀ : 0 < w) (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) :
    Reserved sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) := by
  obtain ⟨u,hu,hi,ho⟩ := P₀.margin
  refine ⟨u,hu,hi,ho,?_⟩
  intro M L hL U hU p η₀ a b β
  let _ := sp.system.finite p
  have hp₁ : 3 ≤ p := by unfold p; linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hη : η₀.val ≤ 1/10 := by change (0:ℝ) ≤ 1/10; norm_num
  have hβ : 1 < β := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hw₀.ne'
  have ha : 0 < a := by unfold a Mobius.Table.unit; norm_num
  have hab : a < b := by unfold a b Mobius.Table.unit; norm_num
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,hc⟩ := Calibration.High.Reprice.external_height sp
    s.setup.orthonormalBasis hν hS hp hw hQ hp₁ hL hU hβ ha hab le_rfl hu.1.le hu.2 hη
  refine ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc,eventually_ge_atTop 6] with j hj h₆
  obtain ⟨v,t,hfit,hmarg,hpt,hsp₀,hfund⟩ := hj
  refine ⟨h₆,v,t,hfit,hmarg,hpt,hsp₀,?_⟩
  intro C₀
  obtain ⟨X,hreserve,hpoint,hsp,hunit,hint,hfixed,hx,⟨J⟩,hco,hN⟩ := hfund C₀
  have hper : X.F.period = (3:ℝ)^w := by
    rw [J.period,t.period]
    unfold β
    rw [Nat.cast_pow,Nat.cast_ofNat]
  have hpw : X.F.period = (width (tri w):ℝ) := by
    rw [width_tri,Nat.cast_pow,Nat.cast_ofNat,hper]
  have he' := J.ends.trans t.book_ends
  refine ⟨X,J,hco,hpw,J.long.trans t.long,J.protect.trans t.protect,
    hreserve,he',t.invariant,hpoint,hsp,hunit,hN,hx,hint,hfixed,field_socket X W (b := t.book) he',
    field_family t J W,?_⟩
  have hh := hg.flexible X hσ hper hi ho he' t.invariant
  have hmore (m) (ev : Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ m) :=
    anchored_of_evidence t J ev hc₀ he hp hw hQ hΔ hσ hgap hl he'
  exact ⟨orbit_scheduled t J hint rfl hh hfree hper _ hmore,
    exact_scheduled t J rfl hh hfree hper (by linarith only [hgap,hσ])
      (fun _ ev => Experiment.Price.tested ev) (fun _ ev => Experiment.Price.compatible ev) _ hmore⟩

theorem Generates.fund (hg : Generates Q Δ σ sp P₀ ρ T₁ hε
    (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ))
    (hc₀ : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hw₀ : 0 < w) (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) :
    Funded sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) := by
  have hw' := hg.reserve hc₀ he hp hw hQ hΔ hσ hgap hl hw₀ s W
  obtain ⟨u,hu,hi,ho,g⟩ := hw'
  refine ⟨u,hu,hi,ho,?_⟩
  intro M L hL U hU p η₀ a b β
  let _ := sp.system.finite p
  obtain ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,hc⟩ := g M L hL U hU
  refine ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨h₆,v,t,hfit,_,hpt,hsp,hpay⟩ := hj
  exact ⟨h₆,v,t,hfit,hpt,hsp,hpay⟩

theorem Generates.witness (hg : Generates Q Δ σ sp P₀ ρ T₁ hε
    (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ))
    (hc₀ : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hw₀ : 0 < w) (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) :
    Witnessed sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) := by
  exact (hg.fund hc₀ he hp hw hQ hΔ hσ hgap hl hw₀ s W).witnessed

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Assigned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealScheduled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.RigidCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Use one realization of the stationary model at every later choice
of order and clearance. The exact schedule keeps both alignments
and the spatially equivariant column for the same experiment. -/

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


theorem Generates.assign (hg : Generates Q Δ σ sp P₀ ρ T₁ hε
    (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ))
    (hc₀ : CanChoose ν S p₀ ε₁) (he : ε₀ ≤ ε₁) (hp : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hΔ : Δ = dimension p₀ Q) (hσ : 0 < σ) (hgap : Δ + 4*σ < 3/2)
    (hl : low Q Δ (Δ+4*σ) = low Q Δ Δ)
    (hw₀ : 0 < w) (s : Stationary v₀) (W : Fields s.coordinates (Δ+2*σ)) :
    Assigned sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W (Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ) := by
  obtain ⟨u,hu,hi,ho⟩ := P₀.margin
  refine ⟨u,hu,hi,ho,?_⟩
  intro M L hL p η₀ a b β
  let _ := sp.system.finite p
  have hp₁ : 3 ≤ p := by unfold p; linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hη : η₀.val ≤ 1/10 := by change (0:ℝ) ≤ 1/10; norm_num
  have hβ : 1 < β := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hw₀.ne'
  have ha : 0 < a := by unfold a Mobius.Table.unit; norm_num
  have hab : a < b := by unfold a b Mobius.Table.unit; norm_num
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,hc⟩ := Calibration.High.Reprice.rigid_height_cost sp
    s.setup.orthonormalBasis hν hS hp hw hQ hp₁ hL hβ ha hab le_rfl hu.1.le hu.2 hη
  refine ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc,eventually_ge_atTop 6] with j hj h₆
  obtain ⟨v,t,X,hsp,hunit,hfixed,⟨J⟩,hco,_⟩ := hj
  have hper : X.F.period = (3:ℝ)^w := by
    rw [J.period,t.period]
    unfold β
    rw [Nat.cast_pow,Nat.cast_ofNat]
  have hpw : X.F.period = (width (tri w):ℝ) := by
    rw [width_tri,Nat.cast_pow,Nat.cast_ofNat,hper]
  have he' := J.ends.trans t.book_ends
  refine ⟨h₆,v,t.withPoint,X,t.movePoint J,hco,hpw,J.long.trans t.long,J.protect.trans t.protect,
    he',t.invariant,t.withPoint_rows,hsp,hunit,hfixed,field_socket X W (b := t.book) he',
    field_family t.withPoint (t.movePoint J) W,?_⟩
  have hh := hg.flexible X hσ hper hi ho he' t.invariant
  refine exact_scheduled t.withPoint (t.movePoint J) rfl hh hfree hper
    (by linarith only [hgap,hσ])
    (fun _ ev => Experiment.Price.tested ev) (fun _ ev => Experiment.Price.compatible ev) _ ?_
  intro m ev
  exact anchored_of_evidence t.withPoint (t.movePoint J) ev hc₀ he hp hw hQ hΔ hσ hgap hl he'

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end

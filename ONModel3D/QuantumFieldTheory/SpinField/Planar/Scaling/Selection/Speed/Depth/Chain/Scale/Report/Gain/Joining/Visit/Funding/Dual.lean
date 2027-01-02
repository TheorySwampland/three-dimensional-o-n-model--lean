module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Transfer

/-! Evaluate the low quote before choosing a high price. The large frame carries the common book, a certified channel and the full protective margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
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
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {e₀ : Tag.Gain} {R₀ : Tag.Vector (Piece.Row i j) → Law A}
    {ε₀ d₂ ε ξ τ t₀ σ : ℝ} {c₀ : Spacing} {h : Tag.Fits ν ε₀ f R₀ e₀ d₂}
    {ρ : Group3 →* Equiv.Perm A}
    {P₀ : Calibration.Stationary.Support ψ f g D}
    {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {v₀ : Model Q Δ (tri w) (A × Tag.Bits)}
    {s : Chain.Scale.Cap.Physical.Stationary v₀} {W : Fields s.coordinates (Δ+2*σ)}
    {hS : IsRawField S} {hψ : Stair.Interior ψ} {θ₀ δ₀ α γ η₁ : ℝ}

open Chain.Lookup.Symmetry.Interval.Leg (Evidence)

local notation "HX" => Evidence hν hS p₀ Q Δ c₀ h hψ ρ ξ θ₀ δ₀ τ α γ t₀ g D η₁ σ


theorem protect_self {κ : Type} (F : Frame κ) {u : ℝ} (h : F.protect = u) :
    {F with protect := u} = F := by
  subst u
  rfl

theorem acquire_twin (hgap : Δ+4*σ < 3/2)
    (hs : Spatial.Twin sp P₀ T₁ hε hν S p₀ c₀ h ξ τ t₀ ρ σ s W HX)
    (M : ℕ) (hL : 4096 ≤ L) (q₀ : Quote sp) :
    ∃ (C₀ : ℝ) (B : Display hν S p₀ sp s.setup.orthonormalBasis M w
      (outerProtection L w) (outerProtection L w) C₀) (a : Pairing B L),
      C₀ = (a.bid q₀).cost ∧ P₀.inner < B.u ∧ P₀.outer < B.u ∧ M ≤ B.j ∧
      ArmedScheduled B.t B.J w σ P₀ ρ T₁ hε
        (fun m => HX m ∧ Anchored B.t B.J hν S p₀ c₀ h ψ ξ τ g t₀ D ρ σ m) := by
  obtain ⟨u,hu,hi,ho,h₀⟩ := hs
  let U := outerProtection L w
  let _ := sp.system.finite ((M:ℝ)+4)
  obtain ⟨d,hd,P,hP,hP',n,l,e,q,c,hfree,hc⟩ := h₀ M L hL U (outer_le hL w)
  let _ := hP'
  obtain ⟨j,⟨h₆,v,tw,t,X₀,J₀,hbook,hends,hcost,hgain,hpw₀,hvw,hspace,_,hp,hv,hsp,hx⟩,hj⟩ :=
    (hc.and (eventually_ge_atTop M)).exists
  let C₀ := (q₀ tw d u U).cost
  obtain ⟨X,J,hco,hpw,hl,hpr,he,hI,_,_,hunit,hN,hpf,hint,hfixed,hb,_,h₁,_⟩ := hx C₀
  have hfit : Fit {t.frame with protect := U} := by
    rw [protect_self t.frame t.protect]
    exact t.result.valid.fit
  have hm : Room.Margins {t.frame with protect := U} t.tuning := by
    rw [protect_self t.frame t.protect]
    exact Room.Ample.margins (Room.Spacious.ample hsp)
  have hfit' : Fit {X.F with protect := U} := by
    rw [protect_self X.F hpr]
    exact X.valid.fit
  have hweak : Fit {tw.frame with protect := U} :=
    hfit.same_ends (tw.period.trans t.period.symm) (tw.long.trans t.long.symm) hends.symm
  let B : Display hν S p₀ sp s.setup.orthonormalBasis M w U U C₀ :=
    ⟨u,hu,d,hd,(M:ℝ)+4,rfl,P,hP,n,l,e,q,c,hfree,j,h₆,v,t,hfit,hm,hp,hsp,
      X,J,hco,hpw,hl,hpr,hfit',he,hI,hunit,hN,hpf,hint,hfixed,hb⟩
  let a : Pairing B L :=
    ⟨rfl,tw,hweak,hpw₀,hvw,hv,hspace,hbook,hends,hcost,hgain,X₀,J₀⟩
  have hper : X.F.period = (3:ℝ)^w := by
    rw [hpw,width_tri,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨C₀,B,a,rfl,hi,ho,hj,?_⟩
  exact armed_scheduled t J hper hgap ho (fun _ ev => Experiment.Price.compatible ev.1) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end

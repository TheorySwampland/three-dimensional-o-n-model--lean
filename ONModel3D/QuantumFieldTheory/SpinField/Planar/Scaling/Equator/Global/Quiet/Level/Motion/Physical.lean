module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Phase
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Conjugation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The disks of the physical net act geometrically on the magnetic sector of a
scale covariant law. For every radius the modular group of the double cone
moves the embedded words by the diamond flow, and its conjugation inverts
the words of spacelike fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Loop.Time
open Projection (Inside leg phaseFactor)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Projection.Inversion (future TwoPoint)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (LocalEmbedding ground)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Light.Plane (nested_le Hilbert)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : LatticeFamily} {p : RealTest}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {Q : FieldLaw 2} {Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField L) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν L p) (hs : Scales Q Δ) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν L z (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter (ℕ × ℕ)} (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hV ht he
local notation "T" => translation hν hV (ht.mono_left hu)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

include hp hQ hs


/-- Every disk of the physical net carries the magnetic field in units of its radius. -/
theorem physical_placed
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (hM : Reconstructs Q M W) (S : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    {J : E →ₗᵢ[ℂ] Hilbert hν (nested_le U hV) (ht.mono_left hu)}
    (hJ : LocalEmbedding (ground S hA hw hM.2.2.2.1) G J)
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (ofSpaceTime s 0 0) x) =
      (T).op (ofSpaceTime s 0 0) (J x)) : 0 ≤ Δ ∧ ∃ c, ∀ {s : ℝ} (h : 0 < s),
    Placed (unit Δ h A) J (double G s) Δ ∧ TwoPoint (unit Δ h A) Δ c := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨hlo,hhi,hy,-⟩ := hg.calibrated hν hS hp hQ hs
  have hgap := hg.gap
  have hq : 0 < 2*Δ := by linarith only [hlo,hgap]
  have h₂ : 2*Δ < 2 := by linarith only [hhi,hgap]
  have hline (r : ℝ) (hr : r > 0) : Rigid.line Q r = Rigid.line Q 1 * r ^ (-(2*Δ)) := by
    rw [← neg_mul]
    exact Rigid.line_of_scales hν hS hp hQ hs r hr
  have hle (r : ℝ) (hr : r > 0) := (hline r hr).le
  have hW := hM.2.2.2.1
  have ho := Rigid.cluster_orthogonal hν hS hQ
  obtain ⟨σ,h,hmem,V₀,hV₀⟩ := Reading.cluster hν hS hp hQ hM hw S.regular (S.adjoint 0) hq hy hle
  have hd := (realWindows_cluster hν hS hp hQ h hq hy hle).1
  have hcov := (Trace.actual_grid hν hS ha hl hn hu hV ht he).covariant
  have hP := Trace.Grid.propagates (Trace.actual_grid hν hS ha hl hn hu hV ht he)
  have hv := translation_vacuum hν hV (ht.mono_left hu)
  obtain ⟨R,hR⟩ := Dilation.physical_space hν hS ha hl hn hu hV ht he K
  have hph (b : Fin 2) (f : RealTest) (hf : Inside future f) : phaseFactor Δ • J (leg A b f) ∈
      (network G (wedgeCoordinates '' Transfer.past 1)).symplComp := by
    obtain ⟨X,hX,-⟩ := Projection.Color.action ho hM S.regular S.adjoint hw b univ
    have hk : Legs A σ (X.comp V₀) b := by
      refine ⟨hmem,fun f hf => ?_,hd⟩
      change X (V₀ (spectralLeg σ f)) = _
      rw [spectralLeg_leg hV₀ hmem f hf,hX]
    have hz := Angle.phase hν hS hp hQ hq h₂ hy h hline K hD hP hY (fun θ => (hR.turn θ).vacuum)
      (fun θ => (hR.turn θ).image) (hk.inNet S hA hw hW hJ) hcov (fun s => hv _)
      (hk.move S hw hW hT) hf
    have he : (J.comp (X.comp V₀)) (spectralLeg σ f) = J (leg A b f) := congrArg J (hk.leg f hf.1)
    rwa [he,mul_div_cancel_left₀ _ two_ne_zero] at hz
  obtain ⟨KN⟩ := MagneticNet.kinematics S hA hw hM
  obtain ⟨C,hC⟩ := Margin.Wedge.conjugation hM S.regular S.adjoint hw
  refine ⟨by linarith only [hq],Rigid.line Q 1,fun {s} hs' => ⟨?_,?_⟩⟩
  · exact placed S hA hw hW hJ hph hcov (fun s => hv _) hT KN K hC hs'
  have hsim := FirstZero.Ball.similar hM (Projection.intrinsic hM).1 hs
  have hw' := rescaled_represents Δ (inv_pos.mpr hs') hw hM.2.2.1 (Projection.intrinsic hM).1 hsim
  have hz := Angle.pair hν hS hp hQ hq h₂ hline hM hw' (rescaled_regular Δ _ S.regular) (S.adjoint 0)
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at hz

/-- The modular group of the disk of radius s moves the embedded words by the diamond flow. -/
theorem physical_moves
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (hM : Reconstructs Q M W) (S : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    {J : E →ₗᵢ[ℂ] Hilbert hν (nested_le U hV) (ht.mono_left hu)}
    (hJ : LocalEmbedding (ground S hA hw hM.2.2.2.1) G J)
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (ofSpaceTime s 0 0) x) =
      (T).op (ofSpaceTime s 0 0) (J x))
    {s : ℝ} (h : 0 < s) {b : ℝ} {v w : Reading} (hv : Flows Δ b v w) :
    boostAt (G).vacuum (double G s) (Real.exp b) (J (value (unit Δ h A) v)) =
      J (value (unit Δ h A) w) := by
  obtain ⟨hΔ,c,hc⟩ := physical_placed hν hS hp hQ hs ha hl hn hu hV ht he K hD hY hM S hA hw hJ hT
  exact cone_moves S hA hw hM.2.2.2.1 hJ h hM (Rigid.cluster_orthogonal hν hS hQ)
    (FirstZero.Ball.similar hM (Projection.intrinsic hM).1 hs) (hc h).1 (hc h).2 hΔ hv

/-- The conjugation of the disk of radius s inverts the embedded words of spacelike fields. -/
theorem physical_mirrors
    (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (hM : Reconstructs Q M W) (S : System A (windows (5/4))) (hA : A.IsLocal) (hw : A.Represents W)
    {J : E →ₗᵢ[ℂ] Hilbert hν (nested_le U hV) (ht.mono_left hu)}
    (hJ : LocalEmbedding (ground S hA hw hM.2.2.2.1) G J)
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hM.2.2.2.1).op (ofSpaceTime s 0 0) x) =
      (T).op (ofSpaceTime s 0 0) (J x))
    {s : ℝ} (h : 0 < s) {v w : Reading} (hv : Inverted Δ v w) :
    (mirror (double_standard G h)).act (J (value (unit Δ h A) v)) = J (value (unit Δ h A) w) := by
  obtain ⟨hΔ,c,hc⟩ := physical_placed hν hS hp hQ hs ha hl hn hu hV ht he K hD hY hM S hA hw hJ hT
  exact cone_mirrors S hA hw hM.2.2.2.1 hJ h hM (Rigid.cluster_orthogonal hν hS hQ)
    (FirstZero.Ball.similar hM (Projection.intrinsic hM).1 hs) (hc h).1 (hc h).2 hΔ hv


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

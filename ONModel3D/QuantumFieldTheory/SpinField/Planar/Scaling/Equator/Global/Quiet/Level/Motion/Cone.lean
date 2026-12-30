module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Reversal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Rigidity

/-! The modular group and the modular conjugation of the double cone over a disk
act on words of the magnetic field, embedded in the physical space, by the
flow of the unit diamond and by its inversion, in the unit of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Filter Set
open Critical.Reconstruction (timeMirror timeMirror_apply)
open Projection (Inside Pulses leg exterior phaseFactor)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Projection.Inversion (region future plane)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (LocalEmbedding ground net)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion ClosedSubmodule
open UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace ComplexConjugate Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Critical.Interaction NonGaussian
open Projection.Inversion (TwoPoint)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W) (hW : IsWightmanMultiplet W)
    {G : Ground H} {J : E →ₗᵢ[ℂ] H} (h : LocalEmbedding (ground S hl hw hW) G J)
    {Δ : ℝ} {s : ℝ} (hs : 0 < s)

/-- The magnetic field in units of s. -/
abbrev unit (Δ : ℝ) {s : ℝ} (hs : 0 < s) (A : JointField 2 E (Fin 2)) : JointField 2 E (Fin 2) :=
  rescaled Δ (inv_pos.mpr hs) A

private theorem pulses_unit {D D' : Set (Point 2)} (hD : IsOpen D')
    (hi : ∀ x, s⁻¹ • x ∈ D → x ∈ D') :
    Pulses (unit Δ hs A) ((net S).alg (wedgeCoordinates '' D')) D := by
  have hp := MagneticNet.pulses S _ (image_open hD)
  rw [image_preimage] at hp
  exact rescaled_pulses Δ (inv_pos.mpr hs) hi hp

include h in
private theorem sees_cone : Sees J (double G s) ((net S).alg (wedgeCoordinates '' cone s)) :=
  h.commutant _ (image_open (cone_open s))

include h in
private theorem sees_outer :
    Sees J (double G s).commutant ((net S).alg (wedgeCoordinates '' outer s)) := by
  intro C hC
  rw [VonNeumannAlgebra.commutant_commutant] at hC
  refine h.commutant _ (image_open (outer_open s)) C ?_
  have hap := G.locality _ _ (image_open (cone_open s)) (image_open (outer_open s))
    fun p hp q hq => cone_apart s hp hq
  exact UniqueCFT.Entropy.PulseWord.Algebra.Apart.symm hap hC

include hs in
private theorem outer_scale {x : Point 2} (hx : s⁻¹ • x ∈ outer 1) : x ∈ outer s := by
  change 1 + |s⁻¹ * x 0| < ‖plane (s⁻¹ • x)‖ at hx
  rw [plane_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),abs_mul,
    abs_of_pos (inv_pos.mpr hs),← mul_lt_mul_iff_right₀ hs,mul_add,mul_one,
    mul_inv_cancel_left₀ hs.ne',mul_inv_cancel_left₀ hs.ne'] at hx
  exact hx

variable {Q : FieldLaw 2} {M : MomentFamily 2} {c : ℝ} (hM : Reconstructs Q M W)
    (ho : OrthogonalLaw Q) (hsim : FirstZero.Ball.Similar (Magnetic.kernel Q) Δ)
    (hpl : Placed (unit Δ hs A) J (double G s) Δ) (ht : TwoPoint (unit Δ hs A) Δ c) (hΔ : 0 ≤ Δ)

include S hl hw hW hM ho hsim

private theorem tools :
    Nonempty (Projection.Sector (unit Δ hs A) region (Projection.single (unit Δ hs A) region)) ∧
      (∀ a, ∃ R : E →ₗᵢ[ℂ] E, ∀ f, R (leg (unit Δ hs A) 0 f) = leg (unit Δ hs A) a f) ∧
      ∃ θ : Conjugation E, Projection.Reverses (unit Δ hs A) θ := by
  have hr := rescaled_regular Δ (inv_pos.mpr hs) S.regular
  have hw' := rescaled_represents Δ (inv_pos.mpr hs) hw hM.2.2.1 (Projection.intrinsic hM).1 hsim
  have had : ∀ i, (unit Δ hs A).adjoint i = i := S.adjoint
  refine ⟨?_,fun a => ?_,?_⟩
  · refine Projection.single_sector (pulses_unit S hs (cone_open s) fun x hx => (cone_scale hs).mp hx) ?_
    have hc := far_cyclic (ground S hl hw hW) (image_open (cone_open s)) (R := s) fun p hp => cone_null hp
    exact hc
  · obtain ⟨R,hR,-⟩ := Projection.Color.action ho hM hr had hw' a region
    exact ⟨R,hR⟩
  · obtain ⟨θ,hθ⟩ := Margin.magnetic_time_reversal_words hM hr hw' had
    refine ⟨θ,fun f g _ hg => ?_⟩
    refine (hθ [(0,JointField.complexify f)]).trans
      (congrArg (fun k => (unit Δ hs A).vector [(0,k)]) ?_)
    ext x
    rw [Margin.timeReflected_apply]
    change conj ((f (timeMirror x) : ℝ) : ℂ) = ((g x : ℝ) : ℂ)
    rw [Complex.conj_ofReal,hg]

include hpl ht hΔ h

/-- The modular group of the double cone moves words by the flow of the diamond. -/
theorem cone_moves {t : ℝ} {v w : Reading} (hv : Flows Δ t v w) :
    boostAt G.vacuum (double G s) (Real.exp t) (J (value (unit Δ hs A) v)) =
      J (value (unit Δ hs A) w) := by
  obtain ⟨⟨S₀⟩,hR,θ,hθ⟩ := tools S hl hw hW hs hM ho hsim
  have hh := hpl.moves S₀ (sees_cone S hl hw hW h)
    (pulses_unit S hs (cone_open s) fun x hx => (cone_scale hs).mp hx) hR ht hΔ hθ hv
  rwa [show J (unit Δ hs A).vacuum.val = G.vacuum from h.vacuum] at hh

/-- The conjugation of the double cone inverts words of spacelike fields. -/
theorem cone_mirrors {v w : Reading} (hv : Inverted Δ v w) :
    (mirror (double_standard G hs)).act (J (value (unit Δ hs A) v)) =
      J (value (unit Δ hs A) w) := by
  obtain ⟨⟨S₀⟩,hR,θ,hθ⟩ := tools S hl hw hW hs hM ho hsim
  have hh := hpl.mirrors S₀ (sees_cone S hl hw hW h) (sees_outer S hl hw hW h)
    (pulses_unit S hs (cone_open s) fun x hx => (cone_scale hs).mp hx)
    (pulses_unit S hs (outer_open s) fun x hx => outer_scale hs hx) hR ht hΔ hθ hv
  have hΩ : J (unit Δ hs A).vacuum.val = G.vacuum := h.vacuum
  have he : ∀ (Ψ : H) (k : StandardAt (double G s) Ψ), Ψ = G.vacuum →
      ∀ x, (mirror k).act x = (mirror (double_standard G hs)).act x := by
    rintro _ k rfl x
    rfl
  rwa [he _ hpl.base hΩ] at hh


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

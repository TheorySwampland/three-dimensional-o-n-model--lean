module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.GeneralShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Covariance
import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith

/-! Single magnetic fields of any color inside a larger local net. A local
embedding of the magnetic net sends the vector of a real field in an open
region to the real local space of the larger net over the same region, and
it respects the translations in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory Set
open Critical.Rotation (EnergyPoint)
open Projection (Inside Pulses leg)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open Rigid.Special.Axis
open Rigid.Special.Axis.MagneticNet (LocalEmbedding ground)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Vacuum (network)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vacuum separates the algebra of a region that is bounded in both null directions. -/
theorem far_cyclic (G : Ground H) {O : Set Point} (ho : IsOpen O) {R : ℝ}
    (hb : ∀ p ∈ O, p.1 < R ∧ p.2.2 < R) : Cyclic (G.net.alg O).commutant G.vacuum := by
  let V : Set Point := {p | R < p.1 ∧ R < p.2.2}
  have hv : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
  refine UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono
    (G.cyclic V hv ⟨(R+1,0,R+1),lt_add_one R,lt_add_one R⟩) (G.locality _ _ ho hv ?_)
  intro p hp r hr
  obtain ⟨h₁,h₂⟩ := hb p hp
  exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg (sub_neg.mpr (h₁.trans hr.1))
    (sub_neg.mpr (h₂.trans hr.2))) (sq_nonneg _)

/-- Real local vectors stay real and local. -/
theorem embed_local {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H} (h : LocalEmbedding N G J)
    {O : Set Point} (ho : IsOpen O) (hc : Cyclic (G.net.alg O).commutant G.vacuum) {x : E}
    (hx : x ∈ network N O) : J x ∈ network G O := by
  refine closure_minimal ?_ ((network G O).isClosed.preimage J.continuous) hx
  rintro _ ⟨X,hX,hs,rfl⟩
  obtain ⟨Y,hY,-,h₁,h₂⟩ := h.strong ho hc hX
  have hm : (1/2 : ℂ) • (Y + star Y) ∈ G.net.alg O :=
    (G.net.alg O).toStarSubalgebra.smul_mem (add_mem hY (star_mem hY)) _
  have ha : IsSelfAdjoint ((1/2 : ℂ) • (Y + star Y)) := by
    refine IsSelfAdjoint.smul ?_ (IsSelfAdjoint.add_star_self Y)
    simp [IsSelfAdjoint]
  have he := selfAdjoint_mem hm ha G.vacuum
  have hv : ((1/2 : ℂ) • (Y + star Y)) G.vacuum = J (X N.vacuum) := by
    rw [← h.vacuum]
    change (1/2 : ℂ) • (Y (J N.vacuum) + star Y (J N.vacuum)) = _
    rw [h₁,h₂,hs.star_eq,← two_smul ℂ,smul_smul]
    norm_num
  rwa [hv] at he

variable {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W) (hW : IsWightmanMultiplet W)
    {G : Ground H} {J : E →ₗᵢ[ℂ] H}

/-- A real field in an open region gives a real local vector of the larger net. -/
theorem embed_leg (h : LocalEmbedding (ground S hl hw hW) G J) {O : Set Point} (ho : IsOpen O)
    (a : Fin 2) {f : RealTest} (hf : Inside (wedgeCoordinates ⁻¹' O) f) :
    J (leg A a f) ∈ network G O := by
  have hk := hf.1.isCompact.image wedgeCoordinates.continuous
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0 : Point)
  let V : Set Point := O ∩ {p | p.1 < R ∧ p.2.2 < R}
  have hv : IsOpen V := ho.inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))
  have hs : Inside (wedgeCoordinates ⁻¹' V) f := by
    refine ⟨hf.1,fun x hx => ⟨hf.2 hx,?_⟩⟩
    have hn := mem_ball_zero_iff.mp (hR ⟨x,hx,rfl⟩)
    exact ⟨(le_abs_self _).trans_lt ((norm_fst_le _).trans_lt hn),
      (le_abs_self _).trans_lt (((norm_snd_le _).trans (norm_snd_le _)).trans_lt hn)⟩
  have hm : leg A a f ∈ network (ground S hl hw hW) V := (MagneticNet.pulses S V hv).leg_mem a hs
  exact Vacuum.mono G inter_subset_left
    (embed_local h hv (far_cyclic G hv fun p hp => hp.2) hm)

variable {σ : Measure EnergyPoint}

/-- The joint spectrum realized by the fields of one color. -/
structure Legs (A : JointField 2 E (Fin 2)) (σ : Measure EnergyPoint) (V : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (a : Fin 2) : Prop where
  mem : ∀ f : RealTest, HasCompactSupport ⇑f → MemLp (Reading.read (windowOf f)) 2 σ
  leg : ∀ f : RealTest, HasCompactSupport ⇑f → V (spectralLeg σ f) = leg A a f
  dense : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
    Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ))

variable {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {a : Fin 2}

omit [CompleteSpace E] in
private theorem Legs.read (h : Legs A σ V a) {f : Boost.Event → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {u : Lp ℂ 2 σ} (hu : ⇑u =ᵐ[σ] Reading.read f) :
    u = spectralLeg σ (Reading.test hf hc) := by
  have hk : HasCompactSupport ⇑(Reading.test hf hc) := (Reading.test_inside hf hc subset_rfl).1
  have he := spectralLeg_apply (h.mem _ hk)
  rw [windowOf_test hf hc] at he
  exact Lp.ext (hu.trans he.symm)

/-- Every color of the magnetic field is local in the larger net. -/
theorem Legs.inNet (h : Legs A σ V a) (hJ : LocalEmbedding (ground S hl hw hW) G J) :
    Crossing.InNet G (J.comp V) := by
  intro O ho f u hf hc hu hs
  rw [h.read hf hc hu]
  change J (V (spectralLeg σ (Reading.test hf hc))) ∈ _
  have hi := Reading.test_inside hf hc hs
  rw [h.leg _ hi.1]
  refine embed_leg S hl hw hW hJ ho a ⟨hi.1,fun x hx => ?_⟩
  have hx' := hi.2 hx
  simpa only [mem_preimage,location_event,wedgeCoordinates_apply] using hx'

omit [CompleteSpace H] in
/-- The phase of the energy is the translation in time. -/
theorem Legs.move (h : Legs A σ V a) {T : Translation H}
    (hT : ∀ s x, J ((Transfer.translation S.regular S.adjoint hw hW).op (ofSpaceTime s 0 0) x) =
      T.op (ofSpaceTime s 0 0) (J x)) (s : ℝ) (x : Lp ℂ 2 σ) :
    (J.comp V) (timePhase s x) = T.op (ofSpaceTime s 0 0) ((J.comp V) x) := by
  have hd := h.dense univ univ_nonempty isOpen_univ
  let F : Lp ℂ 2 σ →L[ℂ] H := (J.comp V).toContinuousLinearMap.comp (timePhase s).toContinuousLinearMap
  let K : Lp ℂ 2 σ →L[ℂ] H := (T.op (ofSpaceTime s 0 0)).comp (J.comp V).toContinuousLinearMap
  suffices he : F = K from DFunLike.congr_fun he x
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨f,hf,rfl⟩
  let b := ofSpaceTime s 0 0
  let g := Transfer.shiftRealTest b f
  have hg : Inside (wedgeCoordinates ⁻¹' univ) g :=
    Transfer.shiftRealTest_inside b ⟨hf.1,fun _ _ => trivial⟩
  have hp : timePhase s (spectralLeg σ f) = spectralLeg σ g := by
    apply Lp.ext
    filter_upwards [timePhase_apply s (spectralLeg σ f),spectralLeg_apply (h.mem f hf.1),
      spectralLeg_apply (h.mem g hg.1)] with z h₁ h₂ h₃
    rw [h₁,h₂,h₃,← read_time_translate]
    refine congrArg (fun w => Reading.read w z) (funext fun p => ?_)
    change f (Reading.event.symm (p - (s,0))) = f (Reading.event.symm p - wedgeCoordinates.symm b)
    refine congrArg f ?_
    rw [map_sub]
    refine congrArg (Reading.event.symm p - ·) ?_
    apply wedgeCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine (location_event _).symm.trans ?_
    rw [ContinuousLinearEquiv.apply_symm_apply,location,zero_add]
    rfl
  change J (V (timePhase s (spectralLeg σ f))) = T.op b (J (V (spectralLeg σ f)))
  rw [hp,h.leg _ hg.1,h.leg _ hf.1,← hT]
  refine congrArg J ?_
  have hm := Transfer.translation_word S.regular S.adjoint hw hW b [(a,JointField.complexify f)]
  exact hm.symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

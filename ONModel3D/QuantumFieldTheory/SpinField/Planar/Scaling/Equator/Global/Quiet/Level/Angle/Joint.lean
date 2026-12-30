module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Continuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Action
public import UniqueCFT.Conformal.Domain.PlaneBoundaryPacket
public import UniqueCFT.Conformal.Modular.Table.Translation
import UniqueCFT.Field.Spectrum.Smear

/-! The joint vector-valued distribution of a Wightman multiplet. A vector is
fixed by the Fourier transform of its test on the spectral cone, so time
translations have positive spectrum and the heat acts by damping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Vacuum Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Minkowski (closedFutureCone)
open Rigid.Special.Axis
open Rigid.Special.Axis.Margin (wedgeCoordinates wedgeCoordinates_apply)
open Rigid.Special.Axis.MagneticNet (joint_congr)
open Rigid.Special.Axis.Transfer (translation translation_word shiftTest shiftTest_apply mapTests)
open UniqueCFT.GNS (tailMomentum)
open UniqueCFT.GNS.Spectrum
open UniqueCFT.GNS.Spectrum.Wick (physics physicsEval physicsEval_apply physics_shift packet_inverse
  heat_packet_apply damping totalTail physical_time_vec realPhase)
open UniqueCFT.Geometry
open OSReconstruction
open scoped Topology InnerProductSpace FourierTransform

/-- Momenta whose tails lie in the closed forward cone. -/
def Momenta (n : ℕ) : Set (Config 2 n) := {p | ∀ i, tailMomentum p i ∈ closedFutureCone 2}

theorem physics_integral {n : ℕ} (φ : Test 2 n) (p : Config 2 n) :
    physics φ p = ∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ)) := by
  have h := UniqueCFT.GNS.physicsFourier_integral φ (flattenCLEquivReal n 3 p)
  rw [show UniqueCFT.GNS.flatPoint (flattenCLEquivReal n 3 p) = p from
    (flattenCLEquivReal n 3).symm_apply_apply p] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W) {n : ℕ}

/-- The vector of a joint test with given labels. -/
def joint (l : Fin n → Fin 2) : Test 2 n →L[ℂ] E := (Projection.Reeh.joint l hr ha hw).choose

theorem joint_product (l : Fin n → Fin 2) (f : Fin n → Window 2) :
    joint hr ha hw l (SchwartzMap.productTensor f) = J.wordVector l f :=
  (Projection.Reeh.joint l hr ha hw).choose_spec.1 f

include hW in
/-- Only the Fourier transform on the spectral cone matters. -/
theorem joint_eq {l : Fin n → Fin 2} {φ ψ : Test 2 n}
    (h : ∀ p ∈ Momenta n, physics φ p = physics ψ p) :
    joint hr ha hw l φ = joint hr ha hw l ψ := by
  refine joint_congr hW (Projection.Reeh.joint l hr ha hw).choose_spec.2 φ ψ fun p hp => ?_
  rw [← physics_integral,← physics_integral]
  exact h p hp

theorem joint_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S T : Test 2 n →L[ℂ] F}
    (h : ∀ f : Fin n → Window 2, S (SchwartzMap.productTensor f) = T (SchwartzMap.productTensor f)) :
    S = T := by
  apply ContinuousLinearMap.ext_on (dense_tensorSpan 2 n)
  rintro _ ⟨f,rfl⟩
  exact h f

/-- Translations of the Wightman space translate the joint test. -/
theorem translation_joint (l : Fin n → Fin 2) (p : Wedge.Point) (φ : Test 2 n) :
    (translation hr ha hw hW).op p (joint hr ha hw l φ) =
      joint hr ha hw l (φ.compSubConstCLM ℂ (fun _ => wedgeCoordinates.symm p)) := by
  let S := ((translation hr ha hw hW).op p).comp (joint hr ha hw l)
  let T := (joint hr ha hw l).comp (SchwartzMap.compSubConstCLM ℂ fun _ => wedgeCoordinates.symm p)
  refine DFunLike.congr_fun (show S = T from joint_ext fun f => ?_) φ
  change (translation hr ha hw hW).op p (joint hr ha hw l (SchwartzMap.productTensor f)) =
    joint hr ha hw l (SchwartzMap.compSubConstCLM ℂ (fun _ => wedgeCoordinates.symm p)
      (SchwartzMap.productTensor f))
  have he : SchwartzMap.compSubConstCLM ℂ (fun _ => wedgeCoordinates.symm p) (SchwartzMap.productTensor f) =
      SchwartzMap.productTensor fun i => shiftTest p (f i) := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.compSubConstCLM_apply,SchwartzMap.productTensor_apply,SchwartzMap.productTensor_apply]
    rfl
  rw [he,joint_product,joint_product,JointField.wordVector,JointField.wordVector,translation_word]
  rw [mapTests,List.map_ofFn]
  rfl

theorem joint_total : UniqueCFT.GNS.Spectrum.Wick.Total
    (fun u : Σ n, (Fin n → Fin 2) × Test 2 n => joint hr ha hw u.2.1 u.2.2) := by
  refine hr.cyclic.mono (Submodule.span_mono ?_)
  rintro _ ⟨w,rfl⟩
  refine ⟨⟨w.length,fun i => (w.get i).1,SchwartzMap.productTensor fun i => (w.get i).2⟩,?_⟩
  change joint hr ha hw _ _ = _
  rw [joint_product,JointField.wordVector]
  exact congrArg J.vector (List.ofFn_get w)

theorem time_point (t : ℝ) : wedgeCoordinates.symm (Wedge.ofSpaceTime t 0 0) = timeShiftVec 2 t := by
  apply wedgeCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,wedgeCoordinates_apply]
  simp [timeShiftVec]

omit [CompleteSpace E] in
theorem shift_continuous (T : Wedge.Translation E) (x : E) : Continuous fun p => T.op p x := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h := (T.strong x).tendsto.comp (show Tendsto (fun q : Wedge.Point => q-p) (𝓝 p) (𝓝 0) by
    simpa using (continuous_id.sub continuous_const).tendsto (x := p) (f := fun q : Wedge.Point => q-p))
  rw [T.zero] at h
  refine (tendsto_iff_dist_tendsto_zero.mp h).congr fun q => ?_
  have he : T.op q x = T.op p (T.op (q-p) x) := by
    conv_lhs => rw [show q = p + (q-p) by abel,T.add]
    rfl
  rw [he]
  exact ((T.iso p).dist_eq _ _).symm

theorem shift_adjoint (T : Wedge.Translation E) (p : Wedge.Point) : (T.op p).adjoint = T.op (-p) := by
  let V := UniqueCFT.Modular.Table.translation T p
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪V y,x⟫_ℂ = ⟪y,V.symm x⟫_ℂ
  exact V.inner_map_eq_flip y x

/-- The unitary group of time translations. -/
def timeGroup : OneParameterUnitaryGroup E where
  U t := (translation hr ha hw hW).op (Wedge.ofSpaceTime t 0 0)
  unitary_left t := by
    rw [shift_adjoint]
    exact (Wedge.Translation.add _ _ _).symm.trans (by rw [neg_add_cancel,Wedge.Translation.zero])
  unitary_right t := by
    rw [shift_adjoint]
    exact (Wedge.Translation.add _ _ _).symm.trans (by rw [add_neg_cancel,Wedge.Translation.zero])
  zero := by
    rw [show Wedge.ofSpaceTime (0:ℝ) 0 0 = 0 by simp [Wedge.ofSpaceTime],Wedge.Translation.zero]
  add s t := by
    rw [show Wedge.ofSpaceTime (s+t) 0 0 = Wedge.ofSpaceTime s 0 0 + Wedge.ofSpaceTime t 0 0 by
      simp [Wedge.ofSpaceTime]; ring,Wedge.Translation.add]
    rfl
  continuous x := (shift_continuous (translation hr ha hw hW) x).comp (by unfold Wedge.ofSpaceTime; fun_prop)

theorem time_joint (l : Fin n → Fin 2) (t : ℝ) (φ : Test 2 n) :
    (timeGroup hr ha hw hW).U t (joint hr ha hw l φ) =
      joint hr ha hw l (timeShiftSchwartzNPoint (d := 2) t φ) := by
  refine (translation_joint hr ha hw hW l _ φ).trans (congrArg _ (SchwartzMap.ext fun x => ?_))
  rw [SchwartzMap.compSubConstCLM_apply,timeShiftSchwartzNPoint_apply,time_point]
  rfl

/-- A function of the energy acts on the test by its values. -/
theorem packet_joint (l : Fin n → Fin 2) (f : TestLine) (φ : Test 2 n) :
    ∃ ψ : Test 2 n, packet (timeGroup hr ha hw hW) f (joint hr ha hw l φ) = joint hr ha hw l ψ ∧
      ∀ p, physics ψ p = f (totalTail p / (2*Real.pi)) * physics φ p := by
  obtain ⟨w,hv⟩ := exists_smear (fun _ => UniqueCFT.Diamond.time : Config 2 n) (𝓕 f) φ
  have hs (r : ℝ) : SchwartzMap.compSubConstCLM ℂ (r • (fun _ => UniqueCFT.Diamond.time : Config 2 n)) φ =
      timeShiftSchwartzNPoint (d := 2) r φ := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.compSubConstCLM_apply,timeShiftSchwartzNPoint_apply,← physical_time_vec]
    rfl
  simp_rw [hs] at hv
  refine ⟨w,?_,fun p => ?_⟩
  · apply ext_inner_left ℂ
    intro x
    rw [inner_packet]
    refine Eq.trans ?_ (hv ((innerSL ℂ x).comp (joint hr ha hw l))).symm
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [time_joint]
    rfl
  · rw [← physicsEval_apply p w,hv]
    simp_rw [physicsEval_apply,physics_shift,← mul_assoc]
    rw [integral_mul_const,packet_inverse]

theorem totalTail_nonneg {p : Config 2 n} (hp : p ∈ Momenta n) : 0 ≤ totalTail p := by
  cases n with
  | zero => simp [totalTail]
  | succ n =>
    have h := (hp 0).1
    rw [tailMomentum,show (Finset.univ.filter fun j : Fin (n+1) => 0 ≤ j) = Finset.univ by ext; simp,
      Finset.sum_apply] at h
    exact h

/-- The energy is nonnegative. -/
theorem time_positive : PositiveSpectrum (timeGroup hr ha hw hW) := by
  intro f hf
  apply ContinuousLinearMap.ext
  intro x
  refine (joint_total hr ha hw).induction (P := fun x => packet (timeGroup hr ha hw hW) f x = 0)
    (isClosed_eq (packet _ f).continuous continuous_const) (fun u => ?_) (map_zero _)
    (fun x y hx hy => by rw [map_add,hx,hy,add_zero]) (fun c x hx => by rw [map_smul,hx,smul_zero]) x
  obtain ⟨ψ,he,hψ⟩ := packet_joint hr ha hw hW u.2.1 f u.2.2
  rw [he,← map_zero (joint hr ha hw u.2.1)]
  refine joint_eq hr ha hw hW fun p hp => ?_
  rw [hψ,hf _ (div_nonneg (totalTail_nonneg hp) (by positivity)),zero_mul,map_zero]
  rfl

/-- The heat damps the total energy of the test. -/
theorem heat_joint (l : Fin n → Fin 2) {t : ℝ} (ht : 0 < t) {φ ψ : Test 2 n}
    (h : ∀ p ∈ Momenta n, physics ψ p = damping t (totalTail p) * physics φ p) :
    continuation (time_positive hr ha hw hW) (UniqueCFT.Diamond.Domain.vertical t) (joint hr ha hw l φ) =
      joint hr ha hw l ψ := by
  rw [packet_phase (time_positive hr ha hw hW) (z := UniqueCFT.Diamond.Domain.vertical t)
    (by simpa using ht.le) (section43PsiZTimeTest t ht)
    (fun _ hp => UniqueCFT.GNS.Spectrum.Wick.time_test_phase ht hp)]
  obtain ⟨χ,he,hχ⟩ := packet_joint hr ha hw hW l (section43PsiZTimeTest t ht) φ
  rw [he]
  refine joint_eq hr ha hw hW fun p hp => ?_
  rw [hχ,h p hp,heat_packet_apply ht (totalTail_nonneg hp)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

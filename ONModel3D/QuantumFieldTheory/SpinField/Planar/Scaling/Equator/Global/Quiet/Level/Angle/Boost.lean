module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz.Geometry
import Mathlib.Tactic.FinCases

/-! Boosts of Euclidean vectors. The boost translates the parameter of the
strip, so the vector of a compact Euclidean test reaches the vector of the
rotated test at the imaginary boost equal to the angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Critical Critical.Vacuum Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open QFTInfra.Foundation.Minkowski (closedFutureCone)
open Rigid.Special.Axis.Transfer (lorentzBoost lorentz_word lorentzTest lorentzTest_apply mapTests)
open UniqueCFT.Diamond (boostEquiv boost_preserving boostMatrix boostMatrix_adjoint boostMatrix_proper)
open UniqueCFT.GNS (tailMomentum)
open UniqueCFT.GNS.Spectrum.Wick (physics)

variable {n : ℕ}

theorem boostEquiv_mulVec (t : ℝ) (x : Point 2) :
    boostEquiv 0 t x = ![Real.cosh t * x 0 + Real.sinh t * x 1,
      Real.sinh t * x 0 + Real.cosh t * x 1,x 2] := by
  change Matrix.mulVec (boostMatrix 0 t) x = _
  ext i
  fin_cases i <;> simp [boostMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- The boost of all points of a configuration. -/
def boostAll (n : ℕ) (t : ℝ) : Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ => boostEquiv 0 t

theorem boostAll_apply (t : ℝ) (x : Config 2 n) (i : Fin n) :
    boostAll n t x i = boostEquiv 0 t (x i) := rfl

def boosted (t : ℝ) (φ : Test 2 n) : Test 2 n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostAll n t).symm φ

theorem physics_boost (t : ℝ) (φ : Test 2 n) (p : Config 2 n) :
    physics (boosted t φ) p = physics φ (boostAll n t p) := by
  rw [physics_integral,physics_integral]
  have hC : MeasurePreserving (boostAll n t) volume volume :=
    volume_preserving_pi fun _ => boost_preserving 0 t
  rw [← hC.integral_comp (boostAll n t).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change φ ((boostAll n t).symm (boostAll n t x)) * _ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine congrArg (fun s : ℂ => φ x * exp (I * s)) (congrArg ofReal (Finset.sum_congr rfl fun i _ => ?_))
  rw [Fin.sum_univ_three,Fin.sum_univ_three,boostAll_apply,boostAll_apply,boostEquiv_mulVec,
    boostEquiv_mulVec]
  simp
  ring

theorem cone_boost (t : ℝ) {x : Point 2} (hx : x ∈ closedFutureCone 2) :
    boostEquiv 0 t x ∈ closedFutureCone 2 := by
  obtain ⟨h0,h1⟩ := hx
  change 0 ≤ x 0 at h0
  change Minkowski.square x ≤ 0 at h1
  rw [UniqueCFT.GNS.Spectrum.square_eq,Fin.sum_univ_two] at h1
  change -(x 0)^2 + ((x 1)^2 + (x 2)^2) ≤ 0 at h1
  have hc := Real.cosh_sq_sub_sinh_sq t
  constructor
  · change 0 ≤ boostEquiv 0 t x 0
    rw [boostEquiv_mulVec]
    change 0 ≤ Real.cosh t * x 0 + Real.sinh t * x 1
    have hx1 : |x 1| ≤ x 0 := abs_le_of_sq_le_sq (by linarith only [h1,sq_nonneg (x 2)]) h0
    have hs : |Real.sinh t| ≤ Real.cosh t := abs_le_of_sq_le_sq (by linarith only [hc]) (Real.cosh_pos t).le
    have hm := mul_le_mul hs hx1 (abs_nonneg _) (Real.cosh_pos t).le
    rw [← abs_mul] at hm
    linarith only [hm,neg_abs_le (Real.sinh t * x 1)]
  · rw [UniqueCFT.GNS.Spectrum.square_eq,Fin.sum_univ_two,boostEquiv_mulVec]
    change -(Real.cosh t * x 0 + Real.sinh t * x 1)^2 +
      ((Real.sinh t * x 0 + Real.cosh t * x 1)^2 + (x 2)^2) ≤ 0
    refine le_of_eq_of_le ?_ h1
    linear_combination ((x 1)^2 - (x 0)^2) * hc

theorem momenta_boost (t : ℝ) {p : Config 2 n} (hp : p ∈ Momenta n) : boostAll n t p ∈ Momenta n := by
  intro i
  have he : tailMomentum (boostAll n t p) i = boostEquiv 0 t (tailMomentum p i) := by
    rw [tailMomentum,tailMomentum,map_sum]
    rfl
  rw [he]
  exact cone_boost t (hp i)

theorem laplace_boost (g : Test 2 n) (t : ℝ) (z : ℂ) (p : Config 2 n) :
    laplace g z (boostAll n t p) = laplace g (t+z) p := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine congrArg (fun s : ℂ => g y * exp (I * s)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.sum_univ_three,Fin.sum_univ_three,boostAll_apply,boostEquiv_mulVec]
  simp only [lifted,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,ofReal_add,ofReal_mul,
    ofReal_cosh,ofReal_sinh,cosh_add,sinh_add]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hW : IsWightmanMultiplet W)

theorem boost_joint (l : Fin n → Fin 2) (t : ℝ) (φ : Test 2 n) :
    lorentzBoost hr ha hw hW t (joint hr ha hw l φ) = joint hr ha hw l (boosted t φ) := by
  let S := (lorentzBoost hr ha hw hW t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (joint hr ha hw l)
  let T := (joint hr ha hw l).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (boostAll n t).symm)
  refine DFunLike.congr_fun (show S = T from joint_ext fun f => ?_) φ
  change lorentzBoost hr ha hw hW t (joint hr ha hw l (SchwartzMap.productTensor f)) =
    joint hr ha hw l (boosted t (SchwartzMap.productTensor f))
  have he : boosted t (SchwartzMap.productTensor f) = SchwartzMap.productTensor fun i =>
      lorentzTest (boostMatrix 0 t) (boostMatrix_proper 0 t) (f i) := by
    apply SchwartzMap.ext
    intro x
    change SchwartzMap.productTensor f ((boostAll n t).symm x) = _
    rw [SchwartzMap.productTensor_apply,SchwartzMap.productTensor_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lorentzTest_apply,boostMatrix_adjoint]
    rfl
  rw [he,joint_product,joint_product,JointField.wordVector,JointField.wordVector]
  refine (lorentz_word hr ha hw hW _ _ _).trans ?_
  rw [mapTests,List.map_ofFn]
  rfl

/-- Boosts act on the kernel through the momenta. -/
theorem Carries.boost {l : Fin n → Fin 2} {k : Config 2 n → ℂ} {v : E}
    (h : Carries hr ha hw l k v) (t : ℝ) :
    Carries hr ha hw l (fun p => k (boostAll n t p)) (lorentzBoost hr ha hw hW t v) := by
  obtain ⟨φ,rfl,hφ⟩ := h
  exact ⟨boosted t φ,(boost_joint hr ha hw hW l t φ).symm,fun p hp =>
    (physics_boost t φ p).trans (hφ _ (momenta_boost t hp))⟩

/-- Two Euclidean vectors at the ends of a strip are linked by the boosts. -/
theorem reach_strip {l : Fin n → Fin 2} {K : Set (Config 2 n)} {α : ℝ} (hα : 0 ≤ α)
    (hK : Chamber K α) {g : Test 2 n} (hg : tsupport ⇑g ⊆ K) {v w : E}
    (hv : Carries hr ha hw l (laplace g 0) v) (hw' : Carries hr ha hw l (laplace g (α * I)) w) :
    Reach (fun t => lorentzBoost hr ha hw hW t) v w α := by
  obtain ⟨F,hd,hc,hF⟩ := exists_strip hr ha hw l hK hg
  have hcov (t : ℝ) {z : ℂ} (hz : z ∈ strip α) : F (t+z) = lorentzBoost hr ha hw hW t (F z) := by
    have hz' : (t:ℂ)+z ∈ strip α := by simpa [strip] using hz
    exact (hF _ hz').unique hr ha hw hW ((hF z hz).boost hr ha hw hW t)
      fun p _ => (laplace_boost g t z p).symm
  have h0 : (0:ℂ) ∈ strip α := by simpa [strip] using hα
  have h1 : (α:ℂ)*I ∈ strip α := by simpa [strip] using hα
  have hb : ∃ C, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ α → ‖F z‖ ≤ C := by
    have hm : MapsTo (fun s : ℝ => (s:ℂ)*I) (Icc 0 α) (strip α) := fun s hs => by simpa [strip] using hs
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.comp (by fun_prop : Continuous fun s : ℝ => (s:ℂ)*I).continuousOn hm)
    refine ⟨C,fun z hz hz' => ?_⟩
    rw [← re_add_im z,hcov z.re (hm ⟨hz,hz'⟩),LinearIsometryEquiv.norm_map]
    exact hC z.im ⟨hz,hz'⟩
  refine ⟨F,hd,hc,hb,fun t => ?_,fun t => ?_⟩
  · have h := hcov t h0
    rw [add_zero] at h
    rw [h,(hF 0 h0).unique hr ha hw hW hv fun _ _ => rfl]
  · rw [hcov t h1,(hF _ h1).unique hr ha hw hW hw' fun _ _ => rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

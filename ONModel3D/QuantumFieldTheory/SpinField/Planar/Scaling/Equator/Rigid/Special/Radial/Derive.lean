module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smooth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

/-! The derivation of smooth local operators under a group of motions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {N : VonNeumannAlgebra H} {X Y : H →L[ℂ] H} {Ω : H}

/-- The commutator with the positive generator of the group. -/
def derive (U : ℝ → Motion H) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  (-Complex.I) • deriv (moved U X) 0

theorem hasDeriv (hX : X ∈ smooth U N) (t : ℝ) :
    HasDerivAt (moved U X) (deriv (moved U X) t) t :=
  (hX.1.differentiable (by simp) t).hasDerivAt

private theorem algebra_closed (N : VonNeumannAlgebra H) : IsClosed (N : Set (H →L[ℂ] H)) := by
  have h : (N : Set (H →L[ℂ] H)) = ⋂ A ∈ N.commutant, {B | A * B = B * A} := by
    ext B
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe]
    rw [← VonNeumannAlgebra.mem_commutant_iff,N.commutant_commutant]
  rw [h]
  exact isClosed_biInter fun A _ => isClosed_eq (by fun_prop) (by fun_prop)

/-- The moved derivative is the derivative of the moved operator. -/
theorem Group.moved_derive (h : Group U) (hX : X ∈ smooth U N) (t : ℝ) :
    moved U (derive U X) t = (-Complex.I) • deriv (moved U X) t := by
  let L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    (LinearMap.mkContinuous (U t).conjStarAlgEquiv.toAlgEquiv.toLinearMap 1 fun A => by
      rw [one_mul]
      exact (StarAlgEquiv.norm_map (U t).conjStarAlgEquiv A).le)
  have h₁ : HasDerivAt (fun s => L (moved U X s)) (L (deriv (moved U X) 0)) 0 :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv hX 0)
  have h₂ : HasDerivAt (fun s => moved U X (t + s)) (deriv (moved U X) t) 0 := by
    have hd := hasDeriv hX (t + 0)
    simpa only [add_zero] using hd.comp_const_add t 0
  have he : (fun s => L (moved U X s)) = fun s => moved U X (t + s) :=
    funext fun s => (h.moved_add t s).symm
  rw [he] at h₁
  rw [← h₁.unique h₂]
  exact map_smul L (-Complex.I) (deriv (moved U X) 0)

theorem Group.derive_mem (h : Group U) (hX : X ∈ smooth U N) : derive U X ∈ smooth U N := by
  have he : moved U (derive U X) = fun t => (-Complex.I) • deriv (moved U X) t :=
    funext (h.moved_derive hX)
  refine ⟨?_,?_⟩
  · rw [he]
    exact ((contDiff_infty_iff_deriv.mp hX.1).2).const_smul (-Complex.I)
  · filter_upwards [hX.2.eventually_nhds] with t ht
    rw [he]
    refine N.toStarSubalgebra.smul_mem ?_ _
    refine (algebra_closed N).mem_of_tendsto (hasDeriv hX t).tendsto_slope ?_
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with s hs
    rw [slope_def_module]
    have hd := sub_mem hs ht.self_of_nhds
    have hc (c : ℝ) {B : H →L[ℂ] H} (hB : B ∈ N) : c • B ∈ N := by
      have hr : c • B = (c:ℂ) • B := (Complex.coe_smul c B).symm
      rw [hr]
      exact N.toStarSubalgebra.smul_mem hB _
    exact hc _ hd

theorem derive_add (hX : X ∈ smooth U N) (hY : Y ∈ smooth U N) :
    derive U (X + Y) = derive U X + derive U Y := by
  have h : moved U (X + Y) = fun t => moved U X t + moved U Y t :=
    funext fun t => map_add (U t).conjStarAlgEquiv X Y
  have hd : HasDerivAt (fun t => moved U X t + moved U Y t)
      (deriv (moved U X) 0 + deriv (moved U Y) 0) 0 := (hasDeriv hX 0).add (hasDeriv hY 0)
  rw [derive,h,hd.deriv,smul_add]
  rfl

theorem derive_smul (hX : X ∈ smooth U N) (c : ℂ) : derive U (c • X) = c • derive U X := by
  have h : moved U (c • X) = fun t => c • moved U X t :=
    funext fun t => map_smul (U t).conjStarAlgEquiv c X
  have hd : HasDerivAt (fun t => c • moved U X t) (c • deriv (moved U X) 0) 0 :=
    (hasDeriv hX 0).const_smul c
  rw [derive,h,hd.deriv,smul_comm]
  rfl

theorem Group.derive_mul (h : Group U) (hX : X ∈ smooth U N) (hY : Y ∈ smooth U N) :
    derive U (X * Y) = derive U X * Y + X * derive U Y := by
  have he : moved U (X * Y) = fun t => moved U X t * moved U Y t :=
    funext fun t => map_mul (U t).conjStarAlgEquiv X Y
  let B := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).bilinearRestrictScalars ℝ
  have hf : HasDerivAt (fun t => moved U X t * moved U Y t)
      (moved U X 0 * deriv (moved U Y) 0 + deriv (moved U X) 0 * moved U Y 0) 0 :=
    B.hasDerivAt_of_bilinear (fun _ => hasDeriv hX 0) (fun _ => hasDeriv hY 0)
  rw [derive,he,hf.deriv,h.moved_zero,h.moved_zero,smul_add,add_comm,← smul_mul_assoc,← mul_smul_comm]
  rfl

theorem derive_star (hX : X ∈ smooth U N) : derive U (star X) = -star (derive U X) := by
  have h : moved U (star X) = fun t => star (moved U X t) :=
    funext fun t => map_star (U t).conjStarAlgEquiv X
  have hd : HasDerivAt (fun t => star (moved U X t)) (star (deriv (moved U X) 0)) 0 :=
    (starL' ℝ : (H →L[ℂ] H) ≃L[ℝ] (H →L[ℂ] H)).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv hX 0)
  rw [derive,h,hd.deriv,derive,star_smul,star_neg,neg_smul,neg_smul,neg_neg]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [hI,neg_smul]

theorem derive_mean (hX : X ∈ smooth U N) (hΩ : ∀ t, U t Ω = Ω) : ⟪Ω,derive U X Ω⟫_ℂ = 0 := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ Ω).comp (ContinuousLinearMap.apply ℂ H Ω)
  have hd : HasDerivAt (fun t => L (moved U X t)) (L (deriv (moved U X) 0)) 0 :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDeriv hX 0)
  have hc : (fun t => L (moved U X t)) = fun _ => ⟪Ω,X Ω⟫_ℂ := by
    funext t
    change ⟪Ω,moved U X t Ω⟫_ℂ = _
    have h := moved_apply (U := U) (X := X) t Ω
    rw [hΩ] at h
    rw [h]
    exact (congrArg (fun v => ⟪v,U t (X Ω)⟫_ℂ) (hΩ t).symm).trans ((U t).inner_map_map Ω (X Ω))
  rw [hc] at hd
  have hz : L (deriv (moved U X) 0) = 0 := hd.unique (hasDerivAt_const _ _)
  change ⟪Ω,(-Complex.I) • (deriv (moved U X) 0) Ω⟫_ℂ = 0
  rw [inner_smul_right]
  exact mul_eq_zero_of_right _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

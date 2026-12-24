module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit

/-! The local Ward identities in a homogeneous phase. The current of the plane
rotation has divergence minus the magnetization against the rotated component,
and every twist kernel is conserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState signedPermutation)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

theorem basicRotation_skew (p q : Fin N) :
    (basicRotation p q).adjoint = -basicRotation p q := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_) |>.symm
  simp only [basicRotation,neg_apply,sub_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,inner_neg_left,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x]
  ring

/-- The plane rotation turns the magnetized axis into the other axis. -/
theorem basicRotation_mean {e q : Fin N} (hqe : q ≠ e) {m : ℝ}
    (hm : magnetization ν = m • EuclideanSpace.single e (1:ℝ)) :
    basicRotation e q (magnetization ν) = m • EuclideanSpace.single q (1:ℝ) := by
  let v (p : Fin N) : SpinSpace N := EuclideanSpace.single p 1
  have h : ⟪v q,v e⟫_ℝ = 0 := by simp [v,EuclideanSpace.inner_single_left,hqe]
  have he : ⟪v e,v e⟫_ℝ = 1 := by simp [v]
  dsimp only [v] at h he
  rw [hm,map_smul]
  simp only [basicRotation,sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    h,he,one_smul,zero_smul,sub_zero]

/-- The discrete divergence of the mean product of the current with the
rotated component is minus the magnetization at coincident sites. -/
theorem divergence_component (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    {e q : Fin N} (hqe : q ≠ e) {m : ℝ}
    (hm : magnetization ν = m • EuclideanSpace.single e (1:ℝ)) (x y : Site) :
    ∑ i : Fin 3, ((∫ σ, current β (basicRotation e q) i x σ * (σ y).val q ∂ν.toMeasure) -
        ∫ σ, current β (basicRotation e q) i (x - Pi.single i 1) σ * (σ y).val q ∂ν.toMeasure) =
      if x = y then -m else 0 := by
  have h := divergence_spin ht hg (basicRotation_skew e q) (EuclideanSpace.single q 1) x y
  have hu (σ : SpinConfiguration N) :
      ⟪EuclideanSpace.single q (1:ℝ),(σ y).val⟫_ℝ = (σ y).val q := by
    simp [EuclideanSpace.inner_single_left]
  have hc : Continuous fun σ : SpinConfiguration N => (σ y).val q := by
    simpa only [hu] using (continuous_const (y := (EuclideanSpace.single q 1 : SpinSpace N))).inner
      (𝕜 := ℝ) (continuous_site y)
  let v : SpinSpace N := EuclideanSpace.single q 1
  have hq : ⟪v,v⟫_ℝ = 1 := by simp [v]
  dsimp only [v] at hq
  rw [basicRotation_mean hqe hm,real_inner_smul_right,hq,mul_one] at h
  simp only [hu,divergence,Finset.sum_mul,sub_mul] at h
  rw [← h]
  have hi (i : Fin 3) (z : Site) := integrable_product (ν := ν)
    (continuous_current (β := β) (T := basicRotation e q) i z) hc
  refine ((integral_finsetSum _ fun i _ => (hi i x).sub (hi i _)).trans
    (Finset.sum_congr rfl fun i _ => integral_sub (hi i x) (hi i _))).symm

/-- Lattice inversion exchanges the two generators in the contact term. -/
theorem contact_comm (hr : IsReflectionPositiveState ν.toMeasure) (j : Fin 3) :
    contact β ν T S j = contact β ν S T j := by
  have hp := hr.cubic 1 (fun _ => -1) (fun _ => .inr rfl)
  have hF (x y : Site) : Continuous fun σ : SpinConfiguration N => ⟪T (σ x).val,S (σ y).val⟫_ℝ :=
    (T.continuous.comp (continuous_site x)).inner (S.continuous.comp (continuous_site y))
  have hi := integral_map hp.aemeasurable (hF 0 (Pi.single j 1)).aestronglyMeasurable
  rw [hp.map_eq] at hi
  have hs := integral_shift hr.stationary (Pi.single j 1)
    (F := fun σ => ⟪T (σ 0).val,S (σ (-Pi.single j 1)).val⟫_ℝ) (hF _ _)
  have h0 : signedPermutation 1 (fun _ => -1) 0 = 0 := by
    funext i
    simp [signedPermutation]
  have h1 : signedPermutation 1 (fun _ => -1) (Pi.single j 1) = -Pi.single j 1 := by
    funext i
    simp [signedPermutation]
  simp only [Function.comp_apply,h0,h1] at hi
  rw [contact,contact,hi,← hs]
  simp only [add_zero,add_neg_cancel,real_inner_comm]

/-- Every twist kernel of a homogeneous phase is conserved. -/
theorem twist_conserved (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : S.adjoint = -S) (j : Fin 3) (y : Site) :
    ∑ i : Fin 3, (twist β ν T S i j y - twist β ν T S i j (y + Pi.single i 1)) = 0 :=
  twist_divergence hν.stationary hν.gibbs hT hS j
    (contact_comm (QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ
      hν.stationary hν.gibbs hν.length) j) y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end

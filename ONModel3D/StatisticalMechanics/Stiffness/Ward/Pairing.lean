module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Mirror
import Mathlib.Tactic.LinearCombination

/-! The reflected pairing of two half divergences in one plane. Conservation
removes every tangential index of the twist kernel. What remains is an average
of the normal kernel on three layers and a nearest-neighbour contact form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Average of the normal twist kernel over the plane and its two neighbours. -/
def layerKernel (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (x : Site) : ℝ :=
  (2 * twist β ν T T 0 0 x + twist β ν T T 0 0 (x + Pi.single 0 1) +
    twist β ν T T 0 0 (x - Pi.single 0 1)) / 4

/-- Second difference of the point mass along the boundary plane. -/
def contactKernel (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (x : Site) : ℝ :=
  (∑ i : Fin 2, contact β ν T T i.succ * (2 * (if x = 0 then 1 else 0) -
    (if x + Pi.single i.succ 1 = 0 then 1 else 0) -
      if x - Pi.single i.succ 1 = 0 then 1 else 0)) / 4

/-- The bilinear form of a law on continuous observables. -/
def form (ν : ProbabilityMeasure (SpinConfiguration N)) :
    C(SpinConfiguration N,ℝ) →ₗ[ℝ] C(SpinConfiguration N,ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F G => ∫ σ, F σ * G σ ∂ν.toMeasure)
    (fun F F' G => by
      simp only [ContinuousMap.add_apply,add_mul]
      exact integral_add (integrable_of_continuous (F.continuous.mul G.continuous))
        (integrable_of_continuous (F'.continuous.mul G.continuous)))
    (fun c F G => by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
      exact integral_const_mul _ _)
    (fun F G G' => by
      simp only [ContinuousMap.add_apply,mul_add]
      exact integral_add (integrable_of_continuous (F.continuous.mul G.continuous))
        (integrable_of_continuous (F.continuous.mul G'.continuous)))
    (fun c F G => by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ c]
      exact integral_const_mul _ _)

theorem form_apply (F G : C(SpinConfiguration N,ℝ)) :
    form ν F G = ∫ σ, F σ * G σ ∂ν.toMeasure := rfl

theorem twist_row (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (i : Fin 3) (y : Site) :
    twist β ν T T i 0 y - twist β ν T T i 0 (y - Pi.single 0 1) +
      ((twist β ν T T i 1 y - twist β ν T T i 1 (y - Pi.single 1 1)) +
        (twist β ν T T i 2 y - twist β ν T T i 2 (y - Pi.single 2 1))) = 0 := by
  have h := twist_divergence_right (β := β) ht hg hT i y
  rw [Fin.sum_univ_three] at h
  linear_combination h

theorem twist_column (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (j : Fin 3) (y : Site) :
    twist β ν T T 0 j y - twist β ν T T 0 j (y + Pi.single 0 1) +
      ((twist β ν T T 1 j y - twist β ν T T 1 j (y + Pi.single 1 1)) +
        (twist β ν T T 2 j y - twist β ν T T 2 j (y + Pi.single 2 1))) = 0 := by
  have h := twist_divergence_self (β := β) ht hg hT j y
  rw [Fin.sum_univ_three] at h
  linear_combination h

/-- The normal second difference is a tangential second difference. -/
theorem twist_second (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) (y : Site) :
    2 * twist β ν T T 0 0 y - twist β ν T T 0 0 (y + Pi.single 0 1) -
        twist β ν T T 0 0 (y - Pi.single 0 1) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (twist β ν T T i.succ j.succ y - twist β ν T T i.succ j.succ (y - Pi.single j.succ 1) -
          twist β ν T T i.succ j.succ (y + Pi.single i.succ 1) +
            twist β ν T T i.succ j.succ (y + Pi.single i.succ 1 - Pi.single j.succ 1)) := by
  simp only [Fin.sum_univ_two,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  have h := twist_column (β := β) ht hg hT 0 (y - Pi.single 0 1)
  simp only [sub_add_cancel,sub_add_eq_add_sub] at h
  linear_combination twist_column (β := β) ht hg hT 0 y - h -
    twist_row (β := β) ht hg hT 1 y - twist_row (β := β) ht hg hT 2 y +
    twist_row (β := β) ht hg hT 1 (y + Pi.single 1 1) +
    twist_row (β := β) ht hg hT 2 (y + Pi.single 2 1)

/-- The reflected product of the half divergences at the origin and at `z`. -/
theorem integral_half_image (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T) {z : Site} (hz : z 0 = 0) :
    (∫ σ, half β T 0 σ * image β T z σ ∂ν.toMeasure) =
      layerKernel β ν T z + contactKernel β ν T z := by
  let J (i : Fin 3) (x : Site) : C(SpinConfiguration N,ℝ) :=
    ⟨current β T i x,continuous_current i x⟩
  let D (i j : Fin 3) (x : Site) : ℝ := if i = j ∧ x = 0 then contact β ν T T i else 0
  have hJ (i j : Fin 3) (x y : Site) : form ν (J i x) (J j y) =
      D i j (y - x) - twist β ν T T i j (y - x) := by
    rw [twist_eq,add_self_div_two,sub_sub_cancel]
    exact integral_currents ht i j x y
  have he : (∫ σ, half β T 0 σ * image β T z σ ∂ν.toMeasure) =
      form ν (J 0 0 + (1/2 : ℝ) • ((J 1 0 - J 1 (0 - Pi.single 1 1)) +
          (J 2 0 - J 2 (0 - Pi.single 2 1))))
        (-J 0 (z - Pi.single 0 1) + (1/2 : ℝ) • ((J 1 z - J 1 (z - Pi.single 1 1)) +
          (J 2 z - J 2 (z - Pi.single 2 1)))) := by
    rw [form_apply]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [half,image,Fin.sum_univ_two,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,J,
      ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.neg_apply,
      ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul]
    ring
  have hn (x : ℤ) (hx : x ≠ 0) : z + Pi.single 0 x ≠ 0 := fun h => hx (by
    simpa [hz] using congrFun h 0)
  have h0 : D 0 0 (z - Pi.single 0 1) = 0 := ite_eq_right (by
    rw [sub_eq_add_neg,← Pi.single_neg]
    exact fun h => hn _ (by norm_num) h.2)
  have hd {i j : Fin 3} (hij : i ≠ j) (x : Site) : D i j x = 0 := ite_eq_right fun h => hij h.1
  rw [he]
  simp only [map_add,map_sub,map_neg,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hJ,sub_zero,zero_sub,sub_neg_eq_add,h0,
    hd (show (0:Fin 3) ≠ 1 by decide),hd (show (0:Fin 3) ≠ 2 by decide),
    hd (show (1:Fin 3) ≠ 0 by decide),hd (show (2:Fin 3) ≠ 0 by decide),
    hd (show (1:Fin 3) ≠ 2 by decide),hd (show (2:Fin 3) ≠ 1 by decide),
    sub_add_eq_add_sub,add_sub_cancel_right]
  have h := twist_column (β := β) ht hg hT 0 (z - Pi.single 0 1)
  have hr := twist_row (β := β) ht hg hT 1 (z + Pi.single 1 1)
  have hs := twist_row (β := β) ht hg hT 2 (z + Pi.single 2 1)
  simp only [sub_add_eq_add_sub,add_sub_cancel_right] at h hr hs
  have hc : contactKernel β ν T z = (2 * D 1 1 z - D 1 1 (z + Pi.single 1 1) -
      D 1 1 (z - Pi.single 1 1) + (2 * D 2 2 z - D 2 2 (z + Pi.single 2 1) -
        D 2 2 (z - Pi.single 2 1))) / 4 := by
    simp only [contactKernel,Fin.sum_univ_two,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,D,
      true_and,mul_sub,mul_ite,mul_one,mul_zero]
    simp only [mul_comm]
  rw [hc,layerKernel]
  linear_combination (1/2 : ℝ) * h - (1/2 : ℝ) * twist_row (β := β) ht hg hT 0 z -
    (1/4 : ℝ) * (twist_row (β := β) ht hg hT 1 z + twist_row (β := β) ht hg hT 2 z - hr - hs) +
    (1/4 : ℝ) * twist_column (β := β) ht hg hT 0 z - (1/4 : ℝ) * h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end

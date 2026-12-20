module

public import ONModel3D.StatisticalMechanics.DotKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! Reflection inequality for two continuous families of boundary features
on a compact spin space. Positivity of the exponential kernel also applies
to the difference of the two weighted integration functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace ReflectionKernel

open DotKernel

variable {X Y I : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [Fintype I] {β : ℝ}

theorem nonneg (hβ : 0 ≤ β) (a : I → C(X,ℝ)) (L : C(X,ℝ) →L[ℝ] ℝ) :
    0 ≤ both L (exponential β a) := by
  have hs := (both L).hasSum (exponential_series β a)
  simp only [map_smul,smul_eq_mul] at hs
  have hn (j : ℕ) : 0 ≤ ((j.factorial : ℝ)⁻¹ * β^j) * both L (gram a ^ j) :=
    mul_nonneg (by positivity) (both_pow_nonneg a L j)
  exact (hn 0).trans (le_hasSum hs 0 fun j _ => hn j)

def pairing (L M : C(X,ℝ) →L[ℝ] ℝ) (K : C(X,C(X,ℝ))) : ℝ :=
  L (ContinuousLinearMap.compLeftContinuous ℝ X M K)

theorem both_sub (L M : C(X,ℝ) →L[ℝ] ℝ) (K : C(X,C(X,ℝ))) :
    both (L-M) K = pairing L L K - pairing L M K - (pairing M L K - pairing M M K) := by
  have he : ContinuousLinearMap.compLeftContinuous ℝ X (L-M) K =
      ContinuousLinearMap.compLeftContinuous ℝ X L K -
      ContinuousLinearMap.compLeftContinuous ℝ X M K := by
    ext x
    rfl
  change (L-M) (ContinuousLinearMap.compLeftContinuous ℝ X (L-M) K) = _
  rw [he,sub_apply,map_sub,map_sub]
  rfl

variable [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]

def functional (f : C(X,ℝ)) (r : C(X,Y)) : C(Y,ℝ) →L[ℝ] ℝ := by
  let D : C(Y,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun K => ∫ x, f x * K (r x) ∂ρ
      map_add' := by
        intro K H
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add
          ((f.continuous.mul (K.continuous.comp r.continuous)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
          ((f.continuous.mul (H.continuous.comp r.continuous)).integrable_of_hasCompactSupport
            (.of_compactSpace _))
      map_smul' := by
        intro c K
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm _ c,integral_const_mul] }
  refine D.mkContinuous (‖f‖ * ρ.real Set.univ) fun K => ?_
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖ * ‖K‖) ?_).trans_eq (mul_right_comm _ _ _)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (K.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

def integral (β : ℝ) (a b : I → C(X,ℝ)) (f g : C(X,ℝ)) : ℝ :=
  ∫ x, ∫ y, f x * g y * Real.exp (β * ∑ i, a i x * b i y) ∂ρ ∂ρ

theorem pairing_functional (β : ℝ) (a : I → C(Y,ℝ)) (f g : C(X,ℝ)) (r s : C(X,Y)) :
    pairing (functional ρ f r) (functional ρ g s) (exponential β a) =
      integral ρ β (fun i => (a i).comp r) (fun i => (a i).comp s) f g := by
  change (∫ x, f x * (∫ y, g y * exponential β a (r x) (s y) ∂ρ) ∂ρ) = _
  simp only [integral, ← integral_const_mul,exponential_apply,ContinuousMap.comp_apply,mul_assoc]

theorem integral_nonneg (hβ : 0 ≤ β) (a : I → C(X,ℝ)) (f : C(X,ℝ)) :
    0 ≤ integral ρ β a a f f := by
  have h := nonneg hβ a (functional ρ f (ContinuousMap.id X))
  exact h.trans_eq (pairing_functional ρ β a f f (ContinuousMap.id X) (ContinuousMap.id X))

variable [SecondCountableTopology X]

theorem integral_comm (β : ℝ) (a b : I → C(X,ℝ)) (f g : C(X,ℝ)) :
    integral ρ β a b f g = integral ρ β b a g f := by
  let H := fun x y => f x * g y * Real.exp (β * ∑ i, a i x * b i y)
  have hc : Continuous H.uncurry :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul
      (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        ((a i).continuous.comp continuous_fst).mul ((b i).continuous.comp continuous_snd))).rexp
  refine (integral_integral_swap (μ := ρ) (ν := ρ)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  simp only [H,mul_comm (f x),mul_comm (a _ x)]

theorem polarization (hβ : 0 ≤ β) (a b : I → C(X,ℝ)) (f g : C(X,ℝ)) :
    2 * integral ρ β a b f g ≤ integral ρ β a a f f + integral ρ β b b g g := by
  let r : C(X,X ⊕ X) := ⟨Sum.inl,continuous_inl⟩
  let s : C(X,X ⊕ X) := ⟨Sum.inr,continuous_inr⟩
  let c : I → C(X ⊕ X,ℝ) := fun i =>
    ⟨Sum.elim (a i) (b i),Continuous.sumElim (a i).continuous (b i).continuous⟩
  have h := nonneg hβ c (functional ρ f r - functional ρ g s)
  rw [both_sub,pairing_functional,pairing_functional,pairing_functional,pairing_functional] at h
  change 0 ≤ integral ρ β a a f f - integral ρ β a b f g -
    (integral ρ β b a g f - integral ρ β b b g g) at h
  rw [integral_comm ρ β b a g f] at h
  linarith

end ReflectionKernel

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison

/-! A comparison with the partition functions retained. Increasing both
systems' common couplings increases the unnormalized difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace ReflectionKernel

open DotKernel

variable {X I J : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype I] [Fintype J]

theorem nonneg_pow_mul (a : I → C(X,ℝ)) (b : J → C(X,ℝ))
    (L : C(X,ℝ) →L[ℝ] ℝ) (n : ℕ) :
    0 ≤ both L (gram a ^ n * exponential 1 b) := by
  induction n generalizing L with
  | zero =>
    rw [pow_zero (gram a),one_mul]
    exact nonneg zero_le_one b L
  | succ n ih =>
    rw [pow_succ' (gram a) n,mul_assoc (gram a) (gram a ^ n) (exponential 1 b)]
    let K := gram a ^ n * exponential 1 b
    change 0 ≤ both L (gram a * K)
    have hs : gram a * K = ∑ i, rankOne (a i) * K :=
      Finset.sum_mul Finset.univ (fun i => rankOne (a i)) K
    rw [hs,map_sum]
    exact Finset.sum_nonneg fun i _ =>
      (ih (weighted L (a i))).trans_eq (both_rankOne_mul L (a i) K).symm

theorem exponential_mono (a : I → C(X,ℝ)) (b : J → C(X,ℝ))
    (L : C(X,ℝ) →L[ℝ] ℝ) :
    both L (exponential 1 b) ≤ both L (exponential 1 a * exponential 1 b) := by
  let R := (both L).comp (ContinuousLinearMap.mul ℝ C(X,C(X,ℝ)) (exponential 1 b))
  have hs := R.hasSum (exponential_series 1 a)
  simp only [map_smul,one_pow,mul_one,smul_eq_mul] at hs
  have hr (K) : R K = both L (K * exponential 1 b) :=
    congrArg (both L) (mul_comm (exponential 1 b) K)
  simp only [hr] at hs
  have hn := le_hasSum hs 0 (fun j _ =>
    mul_nonneg (by positivity) (nonneg_pow_mul a b L j))
  simpa only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero (gram a),one_mul] using hn

theorem integral_mono {K : Type*} [Fintype K] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (a : I → C(X,ℝ)) (b : J → C(X,ℝ))
    (c : K → C(X,ℝ)) (f : C(X,ℝ))
    (he : exponential 1 c = exponential 1 a * exponential 1 b) :
    integral ρ 1 b b f f ≤ integral ρ 1 c c f f := by
  let L := functional ρ f (ContinuousMap.id X)
  have h := exponential_mono a b L
  rw [← he] at h
  change pairing L L (exponential 1 b) ≤ pairing L L (exponential 1 c) at h
  unfold L at h
  rw [pairing_functional,pairing_functional] at h
  exact h

end ReflectionKernel

namespace XY

open DotKernel

variable {I E : Type} [Fintype I] [Fintype E] {A B : E → ℝ}

def pairedGap (q : E → Charge I) (A : E → ℝ) (v : E → Circle) (p : Charge I)
    (u : Circle) : ℝ :=
  (∫ x, realTest p 1 x * angleWeight q A 1 x ∂product I) * partition q A v -
    (∫ x, realTest p u x * angleWeight q A v x ∂product I) * partition q A 1

theorem pairedGap_eq (q : E → Charge I) (hA : ∀ e, 0 ≤ A e)
    (z : E → Circle) (p : Charge I) (w : Circle) :
    pairedGap q A (z*z) p (w*w) =
      2 * ReflectionKernel.integral (product I) 1 (feature q A A z) (feature q A A z)
        (imagTest p w) (imagTest p w) := by
  let K := fun b : (I → Circle) × (I → Circle) =>
    (realTest p 1 b.1 - realTest p (w*w) b.2) *
      (angleWeight q A 1 b.1 * angleWeight q A (z*z) b.2)
  have hk : Continuous K :=
    (((realTest p 1).continuous.comp continuous_fst).sub
      ((realTest p (w*w)).continuous.comp continuous_snd)).mul
      (((continuous_angleWeight _ _ _).comp continuous_fst).mul
        ((continuous_angleWeight _ _ _).comp continuous_snd))
  rw [pairedGap,← paired_integral,← integral_doubleAngles hk]
  simp only [K,insertion_pair,weight_pair q hA (fun _ => le_rfl) z,ReflectionKernel.integral,
    one_mul,mul_assoc,integral_const_mul]

omit [Fintype I] in
theorem feature_exp_add (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e)
    (z : E → Circle) :
    exponential 1 (feature q (A+B) (A+B) z) =
      exponential 1 (feature q A A z) * exponential 1 (feature q B B z) := by
  have hc (e) : 0 ≤ (A+B) e := add_nonneg (hA e) (hB e)
  ext x y
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,exponential_apply,exponential_apply,
    exponential_apply,← Real.exp_add]
  simp only [one_mul,Fintype.sum_prod_type,feature_dot q hA (fun _ => le_rfl),
    feature_dot q hB (fun _ => le_rfl),feature_dot q hc (fun _ => le_rfl),
    ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply]; ring

theorem pairedGap_mono (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) (p : Charge I) (u : Circle) :
    pairedGap q B v p u ≤ pairedGap q A v p u := by
  choose z hz using fun e => exists_square_root (v e)
  obtain ⟨w,rfl⟩ := exists_square_root u
  have hv : z*z = v := funext hz
  subst v
  have hd (e) : 0 ≤ (A-B) e := sub_nonneg.mpr (hA e)
  have he := feature_exp_add q hd hB z
  rw [sub_add_cancel] at he
  rw [pairedGap_eq q hB,pairedGap_eq q (fun e => (hB e).trans (hA e))]
  exact mul_le_mul_of_nonneg_left (ReflectionKernel.integral_mono _ _ _ _ _ he) zero_le_two

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

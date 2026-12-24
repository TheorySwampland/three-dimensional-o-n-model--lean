module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialPhase
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Exponential moments of the current of a general skew generator in a homogeneous
phase. In the frame of the mean the generator is a finite sum of coordinate rotations,
and convexity of the exponential reduces it to single coordinate planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory PhaseDiagram
open Twist
open Generator (axis skew_eq_sum conjugate_skew)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν μ : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Convexity reduces a finite sum in the exponent to single terms. -/
theorem integral_exp_sum_le {ι : Type} (S : Finset ι) (X : ι → SpinConfiguration N → ℝ)
    (hX : ∀ s, Continuous (X s)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ S, (∫ σ, Real.exp (S.card * X s σ) ∂μ.toMeasure) ≤ Real.exp B) :
    (∫ σ, Real.exp (∑ s ∈ S, X s σ) ∂μ.toMeasure) ≤ Real.exp B := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hB
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hle (σ : SpinConfiguration N) : Real.exp (∑ s ∈ S, X s σ) ≤
      ∑ s ∈ S, (S.card : ℝ)⁻¹ * Real.exp (S.card * X s σ) := by
    have hc := convexOn_exp.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
      (p := fun s => S.card * X s σ) (fun _ _ => (inv_pos.mpr hn).le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) fun _ _ => Set.mem_univ _
    simpa only [smul_eq_mul, inv_mul_cancel_left₀ hn.ne'] using hc
  have hc (s : ι) : Continuous fun σ => (S.card : ℝ)⁻¹ * Real.exp (S.card * X s σ) :=
    continuous_const.mul (continuous_const.mul (hX s)).rexp
  refine (integral_mono (integrable (continuous_finsetSum _ fun s _ => hX s).rexp)
    (integrable (continuous_finsetSum _ fun s _ => hc s)) hle).trans ?_
  rw [integral_finsetSum _ fun s _ => integrable (hc s)]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s hs)
    (inv_pos.mpr hn).le).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel_left₀ hn.ne']

/-- Currents of a skew generator in an aligned phase. -/
theorem aligned_current_exp_le {e : Fin N} (h : Face.IsMaximal β e μ) (hβ : 0 < β)
    (hT : T.adjoint = -T) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (P : Finset (Site × Fin 3))
      (b : Site × Fin 3 → ℝ), (∀ x ∈ P, |b x| ≤ δ) →
        (∫ σ, Real.exp (∑ x ∈ P, b x * current β T x.2 x.1 σ) ∂μ.toMeasure) ≤
          Real.exp (C * ∑ x ∈ P, b x ^ 2) := by
  classical
  let S : Finset (Σ _ : Fin N, Fin N) := Finset.univ.sigma fun p => Finset.Ioi p
  let c (s : Σ _ : Fin N, Fin N) : ℝ := (T (axis s.1)) s.2
  obtain ⟨K, hK, hc⟩ : ∃ K : ℝ, 0 < K ∧ ∀ s ∈ S, |S.card * c s| ≤ K := by
    have h0 : 0 ≤ ∑ s ∈ S, |c s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨S.card * (∑ s ∈ S, |c s|) + 1, by positivity, fun s hs => ?_⟩
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun s => |c s|)
      (fun _ _ => abs_nonneg _) hs) (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  have hs : T = ∑ s ∈ S, c s • basicRotation s.1 s.2 := by
    conv_lhs => rw [skew_eq_sum hT]
    exact Finset.sum_sigma' _ _ _
  have hcur (i : Fin 3) (x : Site) (σ : SpinConfiguration N) : current β T i x σ =
      ∑ s ∈ S, c s * current β (basicRotation s.1 s.2) i x σ := by
    simp only [current]
    conv_lhs => rw [hs]
    simp only [sum_apply, smul_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨β * K^2, K⁻¹, mul_pos hβ (pow_pos hK 2), inv_pos.mpr hK, fun P b hb => ?_⟩
  have he (σ : SpinConfiguration N) : ∑ x ∈ P, b x * current β T x.2 x.1 σ =
      ∑ s ∈ S, ∑ x ∈ P, (c s * b x) * current β (basicRotation s.1 s.2) x.2 x.1 σ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hcur, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [he]
  have hsq : 0 ≤ ∑ x ∈ P, b x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine integral_exp_sum_le S _ (fun s => continuous_finsetSum _ fun x _ =>
    continuous_const.mul (Ward.continuous_current x.2 x.1))
      (mul_nonneg (mul_nonneg hβ.le (sq_nonneg K)) hsq) fun s hs => ?_
  have h1 : s.1 < s.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2
  have h2 (σ : SpinConfiguration N) : (S.card : ℝ) *
      ∑ x ∈ P, (c s * b x) * current β (basicRotation s.1 s.2) x.2 x.1 σ =
      ∑ x ∈ P, (S.card * c s * b x) * current β (basicRotation s.1 s.2) x.2 x.1 σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine (integral_congr_ae (ae_of_all _ fun σ => congrArg Real.exp (h2 σ))).trans_le ?_
  refine (basic_exp_le h hβ h1.ne P (fun x => S.card * c s * b x) fun x hx => ?_).trans ?_
  · rw [abs_mul]
    exact (mul_le_mul (hc s hs) (hb x hx) (abs_nonneg _) hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  · refine Real.exp_le_exp.mpr ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    simp only [mul_pow _ (b _), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hc s hs)).1 (abs_le.mp (hc s hs)).2) hsq

/-- Finite sums of currents with small coefficients have Gaussian exponential moments. -/
theorem exists_current_exponential_bound (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (P : Finset (Site × Fin 3)) (b : Site × Fin 3 → ℝ),
      (∀ x ∈ P, |b x| ≤ δ) →
        (∫ σ, Real.exp (∑ x ∈ P, b x * current β T x.2 x.1 σ) ∂ν.toMeasure) ≤
          Real.exp (C * ∑ x ∈ P, b x ^ 2) := by
  let e : Fin N := ⟨0, N.property⟩
  let w : SpinSpace N := spontaneousMagnetization N β • EuclideanSpace.single e 1
  have hw : ‖magnetization ν‖ = ‖w‖ := by
    simp [w, norm_smul, EuclideanSpace.single, PiLp.norm_single, hν.length,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
  let U := (ℝ ∙ (magnetization ν - w))ᗮ.reflection
  have hu : U (magnetization ν) = w := Submodule.reflection_sub hw
  have ha : Face.IsMaximal β e (rotateLaw U ν) :=
    .of_mean (stationary_rotate U hν.stationary) (gibbs_rotate U hν.gibbs)
      ((magnetization_rotate U ν).trans hu)
  obtain ⟨C, δ, hC, hδ, H⟩ := aligned_current_exp_le ha hβ (conjugate_skew U hT)
  refine ⟨C, δ, hC, hδ, fun P b hb => ?_⟩
  have h := H P b hb
  have hr (i : Fin 3) (x : Site) (σ : SpinConfiguration N) :
      current β (conjugate U T) i x (rotateConfig U σ) = current β T i x σ := by
    simp only [current, Generator.rotate_site, Generator.conjugate_apply, U.symm_apply_apply,
      U.inner_map_map]
  have hF : Continuous fun σ : SpinConfiguration N =>
      Real.exp (∑ x ∈ P, b x * current β (conjugate U T) x.2 x.1 σ) :=
    (continuous_finsetSum _ fun x _ =>
      continuous_const.mul (Ward.continuous_current x.2 x.1)).rexp
  rw [Generator.integral_rotate U hF] at h
  simpa only [hr] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey.Profile
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalized tests near the origin of spacetime. In time they satisfy a Gevrey
bound, together with their first derivatives. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Local (times ahead Gevrey)
open scoped Topology ContDiff

private def tensor (a : ℝ → ℝ) (b : Plane → ℝ) (p : Event) : ℝ := a p.1 * b p.2

private theorem along_tensor {a : ℝ → ℝ} {b : Plane → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (e : Event) :
    Divergence.along e (tensor a b) = fun p => e.1 * (deriv a p.1 * b p.2) + a p.1 * fderiv ℝ b p.2 e.2 := by
  funext p
  have h₁ : HasFDerivAt (fun p : Event => a p.1) ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (deriv a p.1)) p := by
    have h := ((ha.differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt
    refine h.congr_fderiv ?_
    ext <;> simp
  have h₂ : HasFDerivAt (fun p : Event => b p.2) ((fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) p :=
    ((hb.differentiable (by simp)) p.2).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt
  have h₃ := (h₁.mul h₂).fderiv
  change fderiv ℝ (fun p : Event => a p.1 * b p.2) p e = _
  rw [show (fun p : Event => a p.1 * b p.2) = (fun p : Event => a p.1) * (fun p : Event => b p.2) from rfl,h₃]
  simp
  ring

private theorem jet_smooth {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem times_tensor {a : ℝ → ℝ} {b : Plane → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : ℕ) :
    times (tensor a b) j = tensor (iteratedDeriv j a) b := by
  induction j with
  | zero => simp [times]
  | succ j ih =>
    have h : times (tensor a b) (j+1) = Divergence.along ahead (times (tensor a b) j) := Function.iterate_succ_apply' _ _ _
    rw [h,ih,along_tensor (jet_smooth ha j) hb,iteratedDeriv_succ]
    funext p
    simp [ahead,tensor]

private theorem gevrey_of_bound {a : ℕ → ℝ} {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : ∀ j, a j ≤ K * L^(j+1) * (j.factorial:ℝ)^2) : Gevrey a ((1+K)*L) := by
  intro j
  refine (h j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₁ : (1:ℝ) ≤ 1+K := le_add_of_nonneg_right hK
  have h₂ : 1+K ≤ (1+K)^(j+1) := le_self_pow₀ h₁ (Nat.succ_ne_zero j)
  linarith only [h₂]

private theorem jet_support {a : ℝ → ℝ} {δ : ℝ} (ha : tsupport a ⊆ Icc (-δ) δ) (n : ℕ) :
    tsupport (iteratedDeriv n a) ⊆ Icc (-δ) δ := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem mass {a : ℝ → ℝ} {δ K : ℝ} (hδ : 0 ≤ δ) (hs : tsupport a ⊆ Icc (-δ) δ) (h : ∀ t, |a t| ≤ K) :
    ∫ t, |a t| ≤ 2*δ*K := by
  have h₁ : (∫ t in Icc (-δ) δ, |a t|) = ∫ t, |a t| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun hh => ht (hs hh),abs_zero]
  have h₂ := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-δ) δ) (f := fun t => |a t|) (C := K)
    (by simp) (fun t _ => by rw [Real.norm_eq_abs,abs_abs]; exact h t)
  rw [h₁,Real.volume_real_Icc_of_le (by linarith only [hδ])] at h₂
  refine (Real.le_norm_self _).trans (h₂.trans_eq ?_)
  ring

theorem exists_bump {δ : ℝ} (hδ : 0 < δ) : ∃ φ : Event → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    (∀ p ∈ tsupport φ, ‖p‖ ≤ δ) ∧ (∀ p, 0 ≤ φ p) ∧ (∫ p, φ p) = 1 ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ i, Gevrey (fun j => ∫ p, |times (Divergence.along (direction i) φ) j p|) A := by
  obtain ⟨ρ,hρ,hc,h₀,h₁,C,hC,hb⟩ := Projection.Gevrey.exists_profile (s := 2) (by norm_num)
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let c := max 1 (R/δ)
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hc₀ : 0 < c := zero_lt_one.trans_le hc₁
  have hcR : R ≤ c*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  let g (t : ℝ) := c * ρ (c*t)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hρ.comp (contDiff_const.mul contDiff_id))
  have hgs : tsupport g ⊆ Icc (-δ) δ := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    have h₂ : ρ (c*t) ≠ 0 := fun h => ht (by simp only [g,h,mul_zero])
    have h₃ := hR (subset_tsupport _ h₂)
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos hc₀] at h₃
    exact abs_le.mp (le_of_mul_le_mul_left (h₃.trans hcR) hc₀)
  have hgi : (∫ t, g t) = 1 := by
    simp only [g]
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => ρ t) c,h₁,abs_of_pos (inv_pos.mpr hc₀),
      smul_eq_mul,mul_one,mul_inv_cancel₀ hc₀.ne']
  have hjet (n : ℕ) (t : ℝ) : |iteratedDeriv n g t| ≤ c * C * (2*c)^n * (n.factorial:ℝ)^2 := by
    have h₂ : iteratedDeriv n g t = c * (c^n * iteratedDeriv n ρ (c*t)) := by
      have h₃ := iteratedDeriv_const_mul_field (n := n) (x := t) c (fun t => ρ (c*t))
      have h₄ := congrFun (iteratedDeriv_comp_const_mul (hρ.of_le (by exact_mod_cast le_top) : ContDiff ℝ n ρ) c) t
      exact h₃.trans (congrArg (c * ·) h₄)
    have h₃ := hb n (c*t)
    rw [show ((n.factorial:ℝ)^(2:ℝ)) = (n.factorial:ℝ)^2 from Real.rpow_two _] at h₃
    rw [h₂,abs_mul,abs_mul,abs_of_pos hc₀,abs_of_pos (pow_pos hc₀ n)]
    calc
      _ ≤ c * (c^n * (C * 2^n * (n.factorial:ℝ)^2)) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  let B : ContDiffBump (0 : Plane) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let h := B.normed volume
  have hh : ContDiff ℝ ∞ h := B.contDiff_normed
  have hhc : HasCompactSupport h := B.hasCompactSupport_normed
  have hhs : tsupport h = Metric.closedBall 0 δ := B.tsupport_normed_eq
  have hs : tsupport (tensor g h) ⊆ Icc (-δ) δ ×ˢ Metric.closedBall 0 δ := by
    refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod Metric.isClosed_closedBall)
    have hp' : g p.1 ≠ 0 ∧ h p.2 ≠ 0 := mul_ne_zero_iff.mp hp
    exact ⟨hgs (subset_tsupport _ hp'.1),hhs ▸ subset_tsupport _ hp'.2⟩
  have hsc : IsCompact (Icc (-δ) δ ×ˢ Metric.closedBall (0:Plane) δ) := isCompact_Icc.prod (isCompact_closedBall 0 δ)
  let H (i : Fin 3) : ℝ := ∫ y, |(Fin.cases h (fun i y => fderiv ℝ h y (EuclideanSpace.single i 1)) i : Plane → ℝ) y|
  have hH (i : Fin 3) : 0 ≤ H i := integral_nonneg fun _ => abs_nonneg _
  let K := 2*δ*(c*C)*∑ i, H i
  have hsum : 0 ≤ ∑ i, H i := Finset.sum_nonneg fun i _ => hH i
  have hK : 0 ≤ K := by positivity
  refine ⟨tensor g h,(hg.comp contDiff_fst).mul (hh.comp contDiff_snd),hsc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun p hp => max_le (abs_le.mpr (hs hp).1) (mem_closedBall_zero_iff.mp (hs hp).2),
    fun p => mul_nonneg (mul_nonneg hc₀.le (h₀ _)) (B.nonneg_normed _),?_,(1+K)*(4*(2*c)),by positivity,fun i => ?_⟩
  · have h₂ := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Plane)) g h
    rw [hgi,B.integral_normed,one_mul] at h₂
    exact h₂
  · refine gevrey_of_bound hK (by positivity) fun j => ?_
    have hprod (a : ℝ → ℝ) (b : Plane → ℝ) : (∫ p, |tensor a b p|) = (∫ t, |a t|) * ∫ y, |b y| := by
      have h₂ := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Plane)) (fun t => |a t|) fun y => |b y|
      rw [← h₂]
      exact integral_congr_ae (.of_forall fun p => abs_mul _ _)
    have hm (n : ℕ) : ∫ t, |iteratedDeriv n g t| ≤ 2*δ*(c * C * (2*c)^n * (n.factorial:ℝ)^2) :=
      mass hδ.le (jet_support hgs n) (hjet n)
    have hle (i : Fin 3) : H i ≤ ∑ i, H i := Finset.single_le_sum (fun i _ => hH i) (Finset.mem_univ i)
    cases i using Fin.cases with
    | zero =>
      have h₂ : Divergence.along (direction 0) (tensor g h) = tensor (deriv g) h := by
        rw [along_tensor hg hh]
        funext p
        simp [direction,ahead,tensor]
      have h₃ : iteratedDeriv j (deriv g) = iteratedDeriv (j+1) g := iteratedDeriv_succ'.symm
      rw [h₂,times_tensor (contDiff_infty_iff_deriv.mp hg).2 hh,h₃,hprod]
      have h₄ : ((j+1).factorial:ℝ)^2 ≤ 4^(j+1) * (j.factorial:ℝ)^2 := by
        have h₅ : ((j:ℝ)+1) ≤ 2^(j+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j+1)).le
        rw [Nat.factorial_succ]
        push_cast
        rw [mul_pow,show (4:ℝ)^(j+1) = (2^(j+1))^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
        gcongr
      calc
        _ ≤ (2*δ*(c * C * (2*c)^(j+1) * ((j+1).factorial:ℝ)^2)) * ∑ i, H i :=
          mul_le_mul (hm (j+1)) (hle 0) (hH 0) (by positivity)
        _ ≤ (2*δ*(c * C * (2*c)^(j+1) * (4^(j+1) * (j.factorial:ℝ)^2))) * ∑ i, H i := by gcongr
        _ = _ := by rw [mul_pow 4]; ring
    | succ i =>
      have h₂ : Divergence.along (direction i.succ) (tensor g h) =
          tensor g fun y => fderiv ℝ h y (EuclideanSpace.single i 1) := by
        rw [along_tensor hg hh]
        funext p
        simp [direction,side,tensor]
      have hdh : ContDiff ℝ ∞ fun y => fderiv ℝ h y (EuclideanSpace.single i 1) :=
        (hh.fderiv_right (by simp)).clm_apply contDiff_const
      rw [h₂,times_tensor hg hdh,hprod]
      have h₃ : (2*c)^j ≤ (4*(2*c))^(j+1) := by
        have h₄ : 1 ≤ 4*(2*c) := by linarith only [hc₁]
        exact (pow_le_pow_left₀ (by positivity) (by linarith only [hc₁]) j).trans (pow_le_pow_right₀ h₄ j.le_succ)
      calc
        _ ≤ (2*δ*(c * C * (2*c)^j * (j.factorial:ℝ)^2)) * ∑ i, H i :=
          mul_le_mul (hm j) (hle i.succ) (hH i.succ) (by positivity)
        _ ≤ (2*δ*(c * C * (4*(2*c))^(j+1) * (j.factorial:ℝ)^2)) * ∑ i, H i := by gcongr
        _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end

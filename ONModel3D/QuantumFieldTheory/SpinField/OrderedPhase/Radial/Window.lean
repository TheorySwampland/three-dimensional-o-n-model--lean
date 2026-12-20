module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FullPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Domination
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! Passing from dyadic samples to centered windows in continuity/small.md,
lines 53–66. A translate of the centered box fits in a dyadic cube whose
side is at most four times the radius. Only nonnegative covariances are
added when enlarging the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory ProbabilityTheory Longitudinal Longitudinal.Sparse
open StatisticalMechanics (shift integral_translate translationInvariant_iff)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState cov_shift)
open scoped Topology

private def cellSites (n : ℕ) : Finset Site := Finset.univ.image (site n)

private def pairSum (K : Site → Site → ℝ) (S : Finset Site) := ∑ x ∈ S, ∑ y ∈ S, K x y

private theorem pairSum_nonneg {K : Site → Site → ℝ} (hp : ∀ x y, 0 ≤ K x y)
    (S : Finset Site) : 0 ≤ pairSum K S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hp x y

private theorem pairSum_box_le {K : Site → Site → ℝ} (hp : ∀ x y, 0 ≤ K x y)
    (ht : ∀ a x y, K (a+x) (a+y) = K x y) {R n : ℕ} (h : 2 * R + 1 ≤ 2^n) :
    pairSum K (box R) ≤ pairSum K (cellSites n) := by
  let a : Site := fun _ => (R : ℤ)
  have hi : Set.InjOn (fun x => a + x) (box R : Set Site) :=
    fun _ _ _ _ he => add_left_cancel he
  have hs : (box R).image (fun x => a + x) ⊆ cellSites n := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have hd (d : Fin 3) : -(R : ℤ) ≤ x d ∧ x d ≤ R :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx d)
    let i : Cell n := fun d => ⟨((R : ℤ) + x d).toNat, by have := hd d; omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    funext d
    change (((R : ℤ) + x d).toNat : ℤ) = (R : ℤ) + x d
    have := hd d
    omega
  unfold pairSum
  refine Finset.sum_le_sum_of_injOn _ hi hs (fun x _ => ?_)
    (fun x _ _ => Finset.sum_nonneg fun y _ => hp x y)
  exact Finset.sum_le_sum_of_injOn _ hi hs (fun y _ => (ht a x y).ge) (fun y _ _ => hp _ y)

private theorem tendsto_pairSum_box {K : Site → Site → ℝ} (hp : ∀ x y, 0 ≤ K x y)
    (ht : ∀ a x y, K (a+x) (a+y) = K x y)
    (hlim : Tendsto (fun n => pairSum K (cellSites n) / ((2 : ℝ)^n)^5) atTop (𝓝 0)) :
    Tendsto (fun R => pairSum K (box R) / (R : ℝ)^5) atTop (𝓝 0) := by
  let l (R : ℕ) := Nat.log 2 R + 2
  have hl : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with R hR
    exact (Nat.le_log_of_pow_le one_lt_two hR).trans (Nat.le_add_right _ _)
  have hu := (hlim.comp hl).const_mul ((4 : ℝ)^5)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (pairSum_nonneg hp _) (by positivity)) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hpos : 0 < (R : ℝ) := by exact_mod_cast hR
  have hlow : 2 * R + 1 ≤ 2^(l R) := by
    have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    change 2 * R + 1 ≤ 2^((Nat.log 2 R).succ + 1)
    rw [pow_succ]
    omega
  have hhigh : (2 : ℝ)^(l R) ≤ 4 * (R : ℝ) := by
    have hm : 2^(l R) ≤ 4 * R := by
      unfold l
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast hm
  change pairSum K (box R) / (R : ℝ)^5 ≤
    4^5 * (pairSum K (cellSites (l R)) / ((2 : ℝ)^(l R))^5)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ pairSum K (cellSites (l R)) * (4 * (R : ℝ))^5 :=
      mul_le_mul (pairSum_box_le hp ht hlow)
        (pow_le_pow_left₀ (by positivity) hhigh 5) (by positivity) (pairSum_nonneg hp _)
    _ = _ := by ring

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : Spin N → ℝ}

private theorem memLp_site (ν : ProbabilityMeasure (SpinConfiguration N)) (hF : Continuous F)
    (x : Site) : MemLp (fun σ => F (σ x)) 2 ν.toMeasure :=
  (hF.comp (continuous_apply x)).memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem fullSample_centered (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : Continuous F) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν F n σ = ((2 : ℝ)^n)^(-(5 : ℝ)/2) *
      ((∑ x ∈ cellSites n, F (σ x)) - ∫ τ, ∑ x ∈ cellSites n, F (τ x) ∂ν.toMeasure) := by
  have hm (x : Site) : (∫ τ, F (τ x) ∂ν.toMeasure) = ∫ τ, F (τ 0) ∂ν.toMeasure := by
    have h := integral_translate x ν (F := fun τ => F (τ 0)) (hF.comp (continuous_apply 0))
    rw [(translationInvariant_iff _).mp hr.stationary x] at h
    simpa only [shift, add_zero] using h.symm
  rw [integral_finsetSum _ (fun x _ => (memLp_site ν hF x).integrable (by norm_num)),
    ← Finset.sum_sub_distrib]
  simp only [fullSample, weightedSample, cellSites, Finset.sum_image (site_injective n).injOn,
    hm, one_mul]

private theorem full_pair_eq (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : Continuous F) (hG : Continuous G) (n : ℕ) :
    (∫ σ, fullSample ν F n σ * fullSample ν G n σ ∂ν.toMeasure) =
      pairSum (fun x y => covariance (fun σ => F (σ x)) (fun σ => G (σ y)) ν.toMeasure)
        (cellSites n) / ((2 : ℝ)^n)^5 := by
  have hs : (((2 : ℝ)^n)^(-(5 : ℝ)/2))^2 = (((2 : ℝ)^n)^5)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [pairSum, ← covariance_fun_sum_fun_sum' (μ := ν.toMeasure)
    (s := cellSites n) (t := cellSites n) (X := fun x σ => F (σ x))
    (Y := fun y σ => G (σ y)) (fun x _ => memLp_site ν hF x) (fun y _ => memLp_site ν hG y),
    covariance]
  simp only [fullSample_centered hr hF, fullSample_centered hr hG,
    mul_mul_mul_comm (((2 : ℝ)^n)^(-(5 : ℝ)/2)) _ (((2 : ℝ)^n)^(-(5 : ℝ)/2))]
  rw [← sq, hs, integral_const_mul, inv_mul_eq_div]

theorem zeroCross_of_full_pair (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : Continuous F) (hG : Continuous G)
    (hnonneg : ∀ x y : Site, 0 ≤ covariance (fun σ => F (σ x)) (fun σ => G (σ y)) ν.toMeasure)
    (hlim : Tendsto (fun n => ∫ σ, fullSample ν F n σ * fullSample ν G n σ ∂ν.toMeasure)
      atTop (𝓝 0)) :
    ZeroCross ν.toMeasure (fun σ => F (σ 0)) (fun σ => G (σ 0)) := by
  have ht := tendsto_pairSum_box hnonneg
    (fun a x y => cov_shift hr a (memLp_site ν hF x) (memLp_site ν hG y))
    (hlim.congr fun n => full_pair_eq hr hF hG n)
  unfold ZeroCross
  refine ht.congr fun R => ?_
  rw [windowCov_eq_of_memLp hr (memLp_site ν hF 0) (memLp_site ν hG 0)]
  simp only [pairSum, Function.comp_def, shift, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

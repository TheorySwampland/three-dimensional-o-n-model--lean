module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial background has a finite-order expansion in curvature.
The coefficients share the cutoff of the flat test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Filter Set Metric Real
open QFTInfra.Foundation (Point radius)
open scoped Topology ContDiff

variable {s R : ℝ}

def roundCoeff (Δ : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (Δ-3-(j:ℝ))) / k.factorial

def roundTerm (Δ : ℝ) (hR : 0 < R) (k : ℕ) (x : Point 2) : ℝ :=
  roundCoeff Δ k * (radius x^2/4)^k * roundTest Δ (s := 0) le_rfl hR x

def roundTaylorBound (Δ s R : ℝ) (n : ℕ) : ℝ :=
  |∏ j ∈ Finset.range (n+1), (Δ-3-(j:ℝ))| *
    (2+s*R^2)^max (Δ-3-((n+1:ℕ):ℝ)) 0 * (s*R^2)^(n+1) / n.factorial

private theorem power_smooth (p : ℝ) {t : ℝ} (ht : -1 < t) :
    ContDiffAt ℝ ∞ (fun u : ℝ => (1+u)^p) t :=
  (contDiff_const.add contDiff_id).contDiffAt.rpow_const_of_ne
    (show (1+t : ℝ) ≠ 0 by linarith)

private theorem power_iterated (p : ℝ) (k : ℕ) {t : ℝ} (ht : -1 < t) :
    iteratedDeriv k (fun u : ℝ => (1+u)^p) t =
      (∏ j ∈ Finset.range k, (p-(j:ℝ))) * (1+t)^(p-(k:ℝ)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have he : ∀ᶠ u in 𝓝 t, -1 < u := Ioi_mem_nhds ht
    have hloc : iteratedDeriv k (fun u : ℝ => (1+u)^p) =ᶠ[𝓝 t]
        fun u => (∏ j ∈ Finset.range k, (p-(j:ℝ))) * (1+u)^(p-(k:ℝ)) :=
      he.mono fun _ hu => ih hu
    rw [iteratedDeriv_succ,hloc.deriv_eq]
    have h := (((hasDerivAt_id' t).const_add 1).rpow_const
      (p := p-(k:ℝ)) (Or.inl (show (1+t : ℝ) ≠ 0 by linarith))).const_mul
        (∏ j ∈ Finset.range k, (p-(j:ℝ)))
    have hsub : p-(k:ℝ)-1 = p-(↑(k+1):ℝ) := by push_cast; ring
    simpa only [Finset.prod_range_succ,one_mul,hsub,mul_assoc] using h.deriv

private theorem power_taylor (Δ : ℝ) (n : ℕ) {u U : ℝ} (hu : 0 ≤ u) (hU : u ≤ U) :
    |(1+u)^(Δ-3) - ∑ k ∈ Finset.range (n+1), roundCoeff Δ k*u^k| ≤
      |∏ j ∈ Finset.range (n+1), (Δ-3-(j:ℝ))| *
        (2+U)^max (Δ-3-((n+1:ℕ):ℝ)) 0 * u^(n+1) / n.factorial := by
  let p := Δ-3
  let f (t : ℝ) := (1+t)^p
  let V := Icc (0:ℝ) (1+U)
  have hv : 0 < 1+U := by linarith
  have h0 : (0:ℝ) ∈ V := ⟨le_rfl,hv.le⟩
  have hu' : u ∈ V := ⟨hu, by linarith⟩
  have hd (k : ℕ) {t : ℝ} (ht : t ∈ V) : ContDiffAt ℝ k f t :=
    (power_smooth p (show -1 < t by linarith only [ht.1])).of_le (by simp)
  have hj (k : ℕ) {t : ℝ} (ht : t ∈ V) :
      iteratedDerivWithin k f V t = (∏ j ∈ Finset.range k, (p-(j:ℝ))) * (1+t)^(p-(k:ℝ)) :=
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hv) (hd k ht) ht).trans
      (power_iterated p k (show -1 < t by linarith only [ht.1]))
  have hb (t : ℝ) (ht : t ∈ V) :
      ‖iteratedDerivWithin (n+1) f V t‖ ≤ |∏ j ∈ Finset.range (n+1), (p-(j:ℝ))| *
        (2+U)^max (p-((n+1:ℕ):ℝ)) 0 := by
    rw [hj (n+1) ht,Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg (by linarith only [ht.1]) _)]
    refine mul_le_mul_of_nonneg_left (?_ : (1+t)^(p-((n+1:ℕ):ℝ)) ≤ _) (abs_nonneg _)
    exact (rpow_le_rpow_of_exponent_le (by linarith only [ht.1]) (le_max_left _ _)).trans
      (rpow_le_rpow (by linarith only [ht.1]) (by linarith only [ht.2]) (le_max_right _ _))
  have hpoly : taylorWithinEval f n V 0 u =
      ∑ k ∈ Finset.range (n+1), roundCoeff Δ k*u^k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hj k h0, roundCoeff]
    simp only [sub_zero, add_zero, one_rpow, mul_one, smul_eq_mul]
    dsimp only [p]
    ring
  have h := taylor_mean_remainder_bound (fun _ ht => (hd (n+1) ht).contDiffWithinAt) hu' hb
  rw [hpoly] at h
  simpa only [f, p, Real.norm_eq_abs, sub_zero] using h

theorem roundTaylorBound_nonneg (Δ : ℝ) (hs : 0 ≤ s) (R : ℝ) (n : ℕ) :
    0 ≤ roundTaylorBound Δ s R n := by
  unfold roundTaylorBound
  positivity

theorem roundTest_expansion (Δ : ℝ) (n : ℕ) (hs : 0 ≤ s) (hR : 0 < R) (x : Point 2) :
    |roundTest Δ hs hR x - ∑ k ∈ Finset.range (n+1), s^k*roundTerm Δ hR k x| ≤
      (closedBall (0:Point 2) (2*R)).indicator (fun _ => roundTaylorBound Δ s R n) x := by
  by_cases hx : radius x < 2*R
  · let u := s*(radius x^2/4)
    let c := roundTest Δ (s := 0) le_rfl hR x
    have hc0 : 0 ≤ c := (roundTest_window Δ le_rfl hR).2 x
    have hb0 : Probe.base Δ 0 x = 1 := by simp [Probe.base]
    have hc1 : c ≤ 1 := (roundTest_le Δ le_rfl hR x).trans_eq hb0
    have hcut : c = smoothTransition (2-radius x^2/R^2) := by
      dsimp only [c]
      rw [roundTest_apply,hb0,one_mul]
    have hf : roundTest Δ hs hR x = (1+u)^(Δ-3)*c := by
      rw [roundTest_apply,hcut,Probe.base]
      congr 1
      have hbase : (1+s*radius x^2/4 : ℝ) = 1+u := by dsimp only [u]; ring
      have hexp : -(3-Δ) = Δ-3 := by ring
      change (1+s*radius x^2/4)^(-(3-Δ)) = _
      rw [hbase,hexp]
    have hpoly : (∑ k ∈ Finset.range (n+1), s^k*roundTerm Δ hR k x) =
        (∑ k ∈ Finset.range (n+1), roundCoeff Δ k*u^k)*c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [roundTerm,u,c]
      rw [mul_pow]
      ring
    have hm : x ∈ closedBall (0:Point 2) (2*R) := by
      rw [mem_closedBall,dist_zero_right]
      exact (Collision.norm_le_radius x).trans hx.le
    have hρ : 0 ≤ radius x := sqrt_nonneg _
    have hsq := pow_le_pow_left₀ hρ hx.le 2
    have hu : 0 ≤ u := by unfold u; positivity
    have hU : u ≤ s*R^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) hs
    rw [indicator_of_mem hm,hf,hpoly,← sub_mul,abs_mul,abs_of_nonneg hc0]
    refine (mul_le_of_le_one_right (abs_nonneg _) hc1).trans ((power_taylor Δ n hu hU).trans ?_)
    unfold roundTaylorBound
    gcongr
  · have hz : 2*R ≤ radius x := le_of_not_gt hx
    simp only [roundTest_zero Δ hs hR hz, roundTerm, roundTest_zero Δ le_rfl hR hz, mul_zero,
      Finset.sum_const_zero, sub_zero, abs_zero]
    exact indicator_nonneg (fun _ _ => roundTaylorBound_nonneg Δ hs R n) _

theorem roundTerm_zero (Δ : ℝ) (hR : 0 < R) (x : Point 2) :
    roundTerm Δ hR 0 x = roundTest Δ (s := 0) le_rfl hR x := by
  simp [roundTerm,roundCoeff]

theorem roundTerm_one (Δ : ℝ) (hR : 0 < R) (x : Point 2) :
    roundTerm Δ hR 1 x =
      (Δ-3) * (radius x^2/4) * roundTest Δ (s := 0) le_rfl hR x := by
  simp [roundTerm,roundCoeff]

theorem roundTest_taylor (Δ : ℝ) (hΔ : Δ ≤ 5) (hs : s ∈ Icc (0:ℝ) 1) (hR : 0 < R)
    (x : Point 2) :
    |roundTest Δ hs.1 hR x - roundTest Δ (s := 0) le_rfl hR x - s*roundTerm Δ hR 1 x| ≤
      (closedBall (0:Point 2) (2*R)).indicator (fun _ => |(Δ-3)*(Δ-4)| * R^4 * s^2) x := by
  have hb : roundTaylorBound Δ s R 1 = |(Δ-3)*(Δ-4)| * R^4 * s^2 := by
    have he : Δ-3-((1+1:ℕ):ℝ) ≤ 0 := by norm_num; linarith
    unfold roundTaylorBound
    rw [max_eq_right he,rpow_zero,mul_one]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
      Nat.cast_zero, Nat.cast_one, sub_zero, Nat.factorial_one, one_mul, div_one]
    rw [show Δ-3-1 = Δ-4 by ring]
    ring
  have h := roundTest_expansion Δ 1 hs.1 hR x
  rw [hb,Finset.sum_range_succ,Finset.sum_range_one,
    pow_zero,pow_one,one_mul,roundTerm_zero,sub_add_eq_sub_sub] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end

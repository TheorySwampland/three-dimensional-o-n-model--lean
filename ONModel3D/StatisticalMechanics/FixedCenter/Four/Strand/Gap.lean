module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Clip

/-! Conditional on the common signed flow, the conditional mean count
on the strong bond loses a fixed fraction of the clipped flow relative
to the count on the weak bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

private theorem root_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    Real.sqrt (x^2+c^2) ≤ x + c - min x c / 2 := by
  rcases _root_.le_total x c with h | h
  · rw [min_eq_left h]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,
      by nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_left h hx]⟩
  · rw [min_eq_right h]
    exact Real.sqrt_le_iff.mpr ⟨by linarith,
      by nlinarith only [sq_nonneg c, mul_le_mul_of_nonneg_left h hc]⟩

private theorem psi_gap {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (j : ℕ) :
    1/2 * min (j:ℝ) c ≤ Bessel.psi k j - Bessel.psi c j + c := by
  linarith only [Bessel.psi_ge hk j, Bessel.psi_le hc j,
    root_le (Nat.cast_nonneg (α := ℝ) j) hc.le]

theorem mean_zero_ge (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hc : 0 < J c) :
    J c - 1 ≤ mean u v J 0 c := by
  rw [Net.mean_eq u v hJ 0 hc]
  have he := Arrow.avg_mono hJ (Arrow.moment_const u v hJ 0 (J c - 1))
    (Net.moment_psi u v hJ 0 hc) (fun _ => Bessel.psi_zero_ge hc _)
  rwa [Arrow.avg_const u v hJ] at he

theorem Link.mean_gap (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (hk : 0 < J k) (hc : 0 < J c) :
    1/2 * avg u v J t (fun m => min (amount k m) (J c)) ≤
      mean u v J t k - mean u v J t c + J c := by
  have hf := Net.moment_psi u v hJ t hk
  have hg := Net.moment_psi u v hJ t hc
  have hi := Arrow.moment_const u v hJ t (J c)
  have hh := hasSum_le (fun m => ?_) ((moment_cap u v hJ t k c).const_mul (1/2)).hasSum
    (((hf.sub hg).add hi).hasSum)
  · rw [Arrow.avg_const_mul, Arrow.avg_add (hf.sub hg) hi, Arrow.avg_sub hf hg,
      Arrow.avg_const u v hJ, ← Net.mean_eq u v hJ t hk, ← Net.mean_eq u v hJ t hc] at hh
    exact hh
  · by_cases hm : atom u v J t m = 0
    · simp [Arrow.law_eq, hm]
    refine mul_le_mul_of_nonneg_left ?_ (Arrow.law_nonneg u v hJ _ m)
    rw [← h.abs_net hoff hm]
    exact psi_gap hk hc _

theorem Link.slope_gap (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (hk : 0 < J k) (hc : 0 < J c) :
    1/2 * avg u v J t (fun m => min (amount k m) (J c)) - J k - 1 ≤
      slope u v J t k - slope u v J t c := by
  unfold Arrow.slope
  linarith only [h.mean_gap hoff hJ t hk hc, Arrow.mean_zero_le u v hJ k,
    mean_zero_ge u v hJ hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end

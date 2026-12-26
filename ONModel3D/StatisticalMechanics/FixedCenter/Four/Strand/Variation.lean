module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Covariance

/-! The mixed covariance on successive bonds is controlled by the mean
on the first one, even when the second is arbitrarily strong. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

theorem Link.cov_le (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) :
    |cov u v J t (fun m => total m k) (fun m => total m c)| ≤ 2 * mean u v J t k := by
  let g (m : Flow E) := Bessel.psi (J c) (net m c).natAbs
  have ht : cov u v J t (fun m => total m k) (fun m => total m c) =
      cov u v J t (fun m => total m k) g := by
    unfold cov
    rw [Net.mixed_eq u v hJ t hc h.ne]
    change _ - _ * mean u v J t c = _
    rw [Net.mean_eq u v hJ t hc]
  rw [ht]
  have hle (m n : Flow E) (hm : atom u v J t m ≠ 0) (hn : atom u v J t n ≠ 0) :
      |g m - g n| ≤ |(net m k : ℝ) - net n k| := by
    unfold g
    rw [← h.abs_net hoff hm, ← h.abs_net hoff hn]
    refine (Bessel.psi_lipschitz hc _ _).trans ?_
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have hv := covariance_le hJ (Arrow.moment_total u v hJ t k) (Arrow.moment_total_sq u v hJ t k)
    (Net.moment_psi u v hJ t hc) (Net.moment_psi_sq u v hJ t hc)
    (Arrow.moment_net u v hJ t k) (Arrow.moment_net_sq u v hJ t k) hle
  unfold g
  linarith only [hv, Ultra.var_total hoff hJ t k, Ultra.var_net hoff hJ t k]

theorem cov_nonneg {f : Flow E → ℝ} (hJ : ∀ e, 0 ≤ J e) (hf : Arrow.moment u v J t f)
    (hf₂ : Arrow.moment u v J t (fun m => f m ^ 2)) : 0 ≤ cov u v J t f f := by
  have hh := covariance_le hJ hf hf₂ hf hf₂ hf hf₂ (fun _ _ _ _ => le_rfl)
  linarith only [hh, abs_nonneg (cov u v J t f f)]

variable [DecidableEq E]

/-- Unit logarithmic increment on each of the two chosen edges. -/
def pair (k c : E) : E → ℝ := Pi.single k 1 + Pi.single c 1

theorem load_pair (k c : E) (m : Flow E) :
    Arrow.load (pair k c) m = (total m k : ℝ) + total m c := by
  rw [show Arrow.load (pair k c) m =
      Arrow.load (Pi.single k 1) m + Arrow.load (Pi.single c 1) m by
        simp only [pair, Arrow.load, Pi.add_apply, mul_add, sum_add_distrib]]
  rw [Arrow.load_single, Arrow.load_single]

theorem cov_load_pair (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k c : E) :
    cov u v J t (fun m => total m k) (Arrow.load (pair k c)) =
      cov u v J t (fun m => total m k) (fun m => total m k) +
      cov u v J t (fun m => total m k) (fun m => total m c) := by
  have hg (e : E) := Arrow.moment_total u v hJ t e
  have hh (e : E) := Arrow.moment_mul (f := fun m => total m k) (g := fun m => total m e)
    (Arrow.moment_total_sq u v hJ t k) (Arrow.moment_total_sq u v hJ t e)
  have he : Arrow.load (pair k c) = fun m => (total m k : ℝ) + total m c :=
    funext (load_pair k c)
  rw [he, cov, cov, cov, Arrow.avg_add (hg _) (hg _)]
  simp_rw [mul_add]
  rw [Arrow.avg_add (hh _) (hh _)]
  ring

theorem Link.cov_pair (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hc : 0 < J c) :
    |cov u v J t (fun m => total m k) (Arrow.load (pair k c))| ≤ 4 * mean u v J t k := by
  rw [cov_load_pair u v hJ t k c]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (cov_nonneg hJ (Arrow.moment_total u v hJ t k)
    (Arrow.moment_total_sq u v hJ t k))]
  linarith only [h.cov_le hoff hJ t hc, Ultra.var_total hoff hJ t k]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end

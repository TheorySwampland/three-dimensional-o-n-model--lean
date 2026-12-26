module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Variation

/-! First and second moments of the absolute current, compared with
the weak-edge slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open Arrow (moment moment_total moment_total_sq avg_mono)
open Net (moment_psi)

def amount (k : E) (m : Flow E) : ℝ := (net m k).natAbs

omit [Fintype E] in
theorem amount_nonneg (k : E) (m : Flow E) : 0 ≤ amount k m := Nat.cast_nonneg _

omit [Fintype E] in
theorem amount_le (k : E) (m : Flow E) : amount k m ≤ total m k := by
  rw [amount, Nat.cast_natAbs, Int.cast_abs]
  exact Arrow.abs_net_le_total _ _

theorem moment_amount (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    moment u v J t (amount k) :=
  (moment_total u v hJ t k).mono fun m =>
    (abs_of_nonneg (amount_nonneg k m)).le.trans ((amount_le k m).trans (le_abs_self _))

theorem moment_amount_sq (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    moment u v J t (fun m => amount k m ^ 2) := by
  simpa only [amount, Nat.cast_natAbs, Int.cast_abs, sq_abs] using Arrow.moment_net_sq u v hJ t k

theorem moment_cap (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k c : E) :
    moment u v J t (fun m => min (amount k m) (J c)) := by
  refine (moment_amount u v hJ t k).mono fun m => ?_
  rw [abs_of_nonneg (le_min (amount_nonneg k m) (hJ c))]
  exact (min_le_left _ _).trans (le_abs_self _)

theorem amount_ge (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hk : 0 < J k) :
    slope u v J t k - J k ≤ avg u v J t (amount k) := by
  have hi := moment_amount u v hJ t k
  have hj := Arrow.moment_const u v hJ t (J k)
  have he := avg_mono hJ (moment_psi u v hJ t hk) (hi.add hj)
    (fun m => Bessel.psi_le_add hk (net m k).natAbs)
  rw [Arrow.avg_add hi hj, Arrow.avg_const u v hJ, ← Net.mean_eq u v hJ t hk] at he
  linarith only [he, Arrow.slope_le_mean u v hJ t k]

theorem amount_sq_le (hoff : ∀ e, u e ≠ v e) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ)
    (hk : J k ≤ slope u v J t k) (hL : 1 ≤ slope u v J t k) :
    avg u v J t (fun m => amount k m ^ 2) ≤ 8 * slope u v J t k ^ 2 := by
  refine (avg_mono hJ (moment_amount_sq u v hJ t k) (moment_total_sq u v hJ t k)
    (fun m => pow_le_pow_left₀ (amount_nonneg k m) (amount_le k m) _)).trans ?_
  have he := Ultra.var_total hoff hJ t k
  change avg u v J t (fun m => (total m k : ℝ) * total m k) -
    mean u v J t k * mean u v J t k ≤ _ at he
  have hu : mean u v J t k ≤ 2 * slope u v J t k := by
    linarith only [hk, Arrow.slope_add_le u v hJ t k]
  have ha := pow_le_pow_left₀ (Arrow.mean_nonneg u v hJ t k) hu 2
  have hb := mul_le_mul_of_nonneg_right hL (Arrow.slope_nonneg u v hJ t k)
  simp only [← sq (total _ k : ℝ)] at he
  linarith only [he, hu, ha, hb]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end

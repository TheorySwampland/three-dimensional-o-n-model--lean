module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Net.Moment

/-! In conditional averages an edge count can be replaced by its Bessel
mean, including when multiplied by a count on a different edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net

open Five.Angular (Flow)
open Arrow (total net avg moment mean moment_total moment_total_sq moment_mul)
open Bessel (psi)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (u v : E → V)
  {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) {k : E} (hk : 0 < J k)

include hJ hk

theorem mean_eq :
    mean u v J t k = avg u v J t (fun m => psi (J k) (net m k).natAbs) := by
  classical
  refine avg_eq k (moment_total u v hJ t k) (moment_psi u v hJ t hk) fun m => ?_
  rw [block_count hk, block_fixed _ (fixed_net k (fun a => psi (J k) a.natAbs))]
  rfl

theorem fixed_mixed {F : Flow E → ℝ} (hF : Fixed k F)
    (hm : moment u v J t (fun m => F m ^ 2)) :
    avg u v J t (fun m => F m * total m k) =
      avg u v J t (fun m => F m * psi (J k) (net m k).natAbs) := by
  classical
  refine avg_eq k (moment_mul hm (moment_total_sq u v hJ t k))
    (moment_mul hm (moment_psi_sq u v hJ t hk)) fun m => ?_
  rw [block_mul_fixed _ hF, block_mul_fixed _ hF, block_count hk,
    block_fixed _ (fixed_net k (fun a => psi (J k) a.natAbs))]
  rfl

theorem mixed_eq {i : E} (hi : i ≠ k) :
    avg u v J t (fun m => (total m i : ℝ) * total m k) =
      avg u v J t (fun m => (total m i : ℝ) * psi (J k) (net m k).natAbs) :=
  fixed_mixed u v hJ t hk (fixed_total hi) (moment_total_sq u v hJ t i)

omit hk in
theorem square_eq :
    avg u v J t (fun m => (total m k : ℝ) ^ 2) =
      avg u v J t (fun m => (net m k : ℝ) ^ 2 + (J k) ^ 2) := by
  classical
  refine avg_eq k (moment_total_sq u v hJ t k)
    ((Arrow.moment_net_sq u v hJ t k).add (Arrow.moment_const u v hJ t _)) fun m => ?_
  rw [block_fixed _ (fixed_net k (fun a => (a : ℝ) ^ 2 + (J k) ^ 2)), block]
  simp only [fill_total]
  rw [(Bessel.hasSum_sq _ _).tsum_eq]
  simp only [order, Nat.cast_natAbs, Int.cast_abs, sq_abs]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Net
end

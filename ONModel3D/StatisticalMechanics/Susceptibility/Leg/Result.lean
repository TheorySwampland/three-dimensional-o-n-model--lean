module

public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Patch

/-! Single-box chemical gain for a height difference of R, as in
neutrality/tile immediately before (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open FixedCenter.Large.Plane (localRatio)
variable {N : ℕ+} {i j : Fin N}

/-- The two field arrows have opposite orientation labels even if they share
a site, so the comparison also applies at zero rise. -/
theorem lower_general {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {u v : E → V} {α : E → ℝ} {R : ℕ} (P : Board.Patch u v α R)
    (i j : Fin N) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {h : ℝ} (hh : 0 ≤ h) (t : ℝ)
    (σ : V → Spin N) :
    (h^2 / 4) * Real.exp (|t| * R - h * P.sites.card) * P.read i j J σ ≤
      localRatio i j u v (Board.restrict u v J P.sites)
        (fun x => if x ∈ P.sites then h else 0) (fun e => t * α e) σ := by
  have hg := gain u v (edge_nonneg P i j σ hJ) (site_nonneg P i j σ hh)
    (site_sum P i j σ hh) (fun x => t * P.height x) P.x P.y
  rw [← mul_sub, abs_mul, P.rise, site, site, ite_eq_left P.hx, ite_eq_left P.hy] at hg
  rw [localRatio, site_coupling, patch_gradient, read_eq]
  exact le_trans (le_of_eq (by ring)) hg

/-- The lower bound used on each translated or reflected box. -/
theorem lower {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {u v : E → V} {α : E → ℝ} {R : ℕ} (P : Board.Patch u v α R) (_hR : 0 < R)
    (_hij : i ≠ j) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {h : ℝ} (hh : 0 < h) (t : ℝ)
    (σ : V → Spin N) :
    (h^2 / 4) * Real.exp (|t| * R - h * P.sites.card) * P.read i j J σ ≤
      localRatio i j u v (Board.restrict u v J P.sites)
        (fun x => if x ∈ P.sites then h else 0) (fun e => t * α e) σ :=
  lower_general P i j hJ hh.le t σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end

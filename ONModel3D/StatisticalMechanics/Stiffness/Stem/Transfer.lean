module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional means at two sites. The free two-point function carries a
mean from one site to the other, and a path of neighbours carries it at the
cost of the amplitudes, continuity/stem.md (5) and continuity/span.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS (correlation mean average)
open Color (magnet height)
open Directional (adjacent)
open scoped Classical Topology

variable {β : ℝ} {a : Site → ℝ} {x y z : Site}

theorem site_zero (a : Site → ℝ) : Frozen.site 0 a = 0 := funext fun x => zero_mul (a x)

/-- The free two-point function carries a mean sign between sites. -/
theorem free_mul_magnet_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    free β a x y * magnet β 0 a y ≤ magnet β 0 a x := by
  have hJ := Frozen.bond_nonneg hβ ha
  have h (x : Site) := Frozen.tendsto_plus hJ (Frozen.site 0 a) (Frozen.continuous_sign x)
  refine le_of_tendsto_of_tendsto ((tendsto_free hβ ha x y).mul (h y)) (h x) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  let J := Local.pairs Λ (Frozen.bond β a)
  let g := Local.exterior Λ (Frozen.bond β a) (Frozen.site 0 a)
  have hK := pairs_bond_nonneg hβ ha Λ
  have hg : ∀ i, 0 ≤ g i := Local.exterior_nonneg hJ fun x => by rw [site_zero]; exact le_rfl
  have hm (i : ↥Λ) : Frozen.plus Λ (Frozen.bond β a) (Frozen.site 0 a)
      (fun ω => ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω i.val)) =
        mean J g i := by
    rw [Local.plus_eq_average]
    exact congrArg _ (funext fun b => congrArg _ (Local.extend_in b i))
  rw [hm ⟨x, hx⟩, hm ⟨y, hy⟩, freeBox_in β a hx hy]
  have h1 : correlation J 0 ⟨x, hx⟩ ⟨y, hy⟩ ≤ correlation J g ⟨x, hx⟩ ⟨y, hy⟩ :=
    (le_abs_self _).trans (IsingI.Barrier.abs_correlation_le
      (fun i j => (abs_of_nonneg (hK i j)).le) (fun i => by simpa using hg i) _ _)
  have h2 := Local.cov_one_two_nonneg hK hg ⟨y, hy⟩ ⟨x, hx⟩ ⟨y, hy⟩
  have he : (fun σ : ↥Λ → Bool => ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn (σ ⟨y, hy⟩) *
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn (σ ⟨x, hx⟩) *
        ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn (σ ⟨y, hy⟩))) =
      fun σ => ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn (σ ⟨x, hx⟩) := by
    funext σ
    linear_combination (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn (σ ⟨x, hx⟩)) *
      ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.sgn_sq (σ ⟨y, hy⟩)
  rw [Local.cov, he, sub_nonneg, mul_comm] at h2
  exact (mul_le_mul_of_nonneg_right h1 (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mean_nonneg _ hK _ hg _)).trans h2

/-- The free two-point function is below the one with positive exterior signs. -/
theorem free_le_correlation (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    free β a x y ≤ Color.correlation β 0 a x y := by
  have hJ := Frozen.bond_nonneg hβ ha
  have h := Frozen.tendsto_plus hJ (Frozen.site 0 a)
    ((Frozen.continuous_sign x).mul (Frozen.continuous_sign y))
  refine le_of_tendsto_of_tendsto (tendsto_free hβ ha x y) h ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  have hg : ∀ i, 0 ≤ Local.exterior Λ (Frozen.bond β a) (Frozen.site 0 a) i :=
    Local.exterior_nonneg hJ fun x => by rw [site_zero]; exact le_rfl
  have hm : Frozen.plus Λ (Frozen.bond β a) (Frozen.site 0 a)
      (fun ω => ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω x) *
        ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.sign (ω y)) =
        correlation (Local.pairs Λ (Frozen.bond β a))
          (Local.exterior Λ (Frozen.bond β a) (Frozen.site 0 a)) ⟨x, hx⟩ ⟨y, hy⟩ := by
    rw [Local.plus_eq_average]
    exact congrArg _ (funext fun b => congrArg₂ (· * ·)
      (congrArg _ (Local.extend_in b ⟨x, hx⟩)) (congrArg _ (Local.extend_in b ⟨y, hy⟩)))
  refine le_trans ?_ (le_of_eq hm.symm)
  rw [freeBox_in β a hx hy]
  exact (le_abs_self _).trans (IsingI.Barrier.abs_correlation_le
    (fun i j => (abs_of_nonneg (pairs_bond_nonneg hβ ha Λ i j)).le)
      (fun i => by simpa using hg i) _ _)

/-- One positive mean sign makes all of them positive. -/
theorem magnet_pos (hβ : 0 < β) (ha : IsInner a) (h : 0 < magnet β 0 a y) (x : Site) :
    0 < magnet β 0 a x :=
  (mul_pos (free_pos hβ ha x y) h).trans_le (free_mul_magnet_le hβ.le ha.nonneg x y)

theorem depth_eq (ha : IsInner a) (h : 0 < magnet β 0 a x) :
    depth β a x = toll a x - Real.log (magnet β 0 a x) := by
  rw [depth, height, Real.log_mul (ha x).1.ne' h.ne', toll]
  ring

theorem depth_nonneg (hβ : 0 ≤ β) (ha : IsInner a) (x : Site) : 0 ≤ depth β a x :=
  neg_nonneg.mpr (Real.log_nonpos (Color.height_nonneg hβ le_rfl ha.nonneg x)
    ((Color.height_le ha.nonneg x).trans (ha x).2))

/-- The costs of the means differ by at most the free distance, up to the
amplitudes at both ends, continuity/stem.md (5). -/
theorem depth_le (hβ : 0 < β) (ha : IsInner a) (h : 0 < magnet β 0 a y) (x : Site) :
    depth β a x ≤ depth β a y + distance β a x y + toll a x := by
  have h1 := free_pos hβ ha x y
  have h2 := Real.log_le_log (mul_pos h1 h) (free_mul_magnet_le hβ.le ha.nonneg x y)
  rw [Real.log_mul h1.ne' h.ne'] at h2
  rw [depth_eq ha (magnet_pos hβ ha h x), depth_eq ha h, distance]
  linarith only [h2, toll_nonneg ha y]

theorem abs_depth_sub_le (hβ : 0 < β) (ha : IsInner a) (h : 0 < magnet β 0 a z) (x y : Site) :
    |depth β a x - depth β a y| ≤ distance β a x y + toll a x + toll a y := by
  have h1 := depth_le hβ ha (magnet_pos hβ ha h y) x
  have h2 := depth_le hβ ha (magnet_pos hβ ha h x) y
  rw [distance_comm] at h2
  have hx := toll_nonneg ha x
  have hy := toll_nonneg ha y
  exact abs_le.mpr ⟨by linarith only [h2, hx], by linarith only [h1, hy]⟩

/-- A step to a neighbour, continuity/span.md (4). -/
theorem depth_step (hβ : 0 < β) (ha : IsInner a) (h : 0 < magnet β 0 a z) (hy : y ∈ adjacent x) :
    depth β a x ≤ bondCost β + 2 * toll a x + depth β a y := by
  have hm := magnet_pos hβ ha h y
  have h1 := Color.height_neighbour (s := 0) hβ.le le_rfl ha.mem hy
  have ht := tanh_pos hβ
  have hx := (ha x).1
  have hp : 0 < height β 0 a y := mul_pos (ha y).1 hm
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul ht.ne' (by positivity), Real.log_pow] at h2
  unfold depth bondCost toll
  push_cast at h2
  linarith only [h2]

/-- The mean sign divided by its own amplitude is bounded by the mean at a neighbour. -/
theorem ratio_step (hβ : 0 < β) (ha : IsInner a) (h : 0 < magnet β 0 a z) (hy : y ∈ adjacent x) :
    -Real.log (magnet β 0 a x / a x) ≤ bondCost β + depth β a y := by
  have hm := magnet_pos hβ ha h
  have hx := (ha x).1
  have ht := tanh_pos hβ
  have hp : 0 < height β 0 a y := mul_pos (ha y).1 (hm y)
  have h1 := Color.tanh_mul_magnet_le (s := 0) hβ.le le_rfl ha.nonneg hy
  have h2 := Color.mul_tanh_le hβ.le (t := a x * a y) ⟨mul_nonneg (ha.nonneg x) (ha.nonneg y),
    (mul_le_of_le_one_right (ha.nonneg x) (ha y).2).trans (ha x).2⟩
  have h3 := (mul_le_mul_of_nonneg_right h2 (hm y).le).trans h1
  have h4 : Real.tanh β * height β 0 a y ≤ magnet β 0 a x / a x := by
    rw [le_div_iff₀ hx, height]
    calc _ = a x * a y * Real.tanh β * magnet β 0 a y := by ring
      _ ≤ _ := h3
  have h5 := Real.log_le_log (mul_pos ht hp) h4
  rw [Real.log_mul ht.ne' hp.ne'] at h5
  unfold bondCost depth
  linarith only [h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end

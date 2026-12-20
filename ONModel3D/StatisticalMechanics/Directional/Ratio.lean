module

public import ONModel3D.StatisticalMechanics.Directional.Posterior
public import ONModel3D.StatisticalMechanics.Directional.Exposure

/-! The one-site likelihood ratio and exceptional mass in
ising-ii/random.md, lines 101–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem ratio_le (hb : 0 ≤ β) {z w : M.Letter} {s t x y : Spin N}
    (hs : s ∈ M.good z) (ht : t ∈ M.good z) (hx : x ∈ M.good w) (hy : y ∈ M.good w)
    {r : ℝ} (hr : 0 ≤ r) :
    r * Real.exp (β * ⟪s.val - t.val, x.val⟫_ℝ) ≤
      Real.exp (4 * M.cost z w) * (r * Real.exp (β * ⟪s.val - t.val, y.val⟫_ℝ)) := by
  have h := (le_abs_self _).trans (M.interaction_le hb hs ht hx hy)
  rw [inner_sub_right, mul_sub] at h
  rw [mul_left_comm (Real.exp (4 * M.cost z w)) r, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)) hr

theorem leak_local (hb : 0 ≤ β) (U : Finset Site) (b : Boundary N) (i : Site)
    (σ : SpinConfiguration N) (z : M.Letter) :
    (∫ s in (M.good z)ᶜ, Real.exp (β * exposure U b i σ s) * M.prob s z ∂sphereLaw N) ≤
      M.alpha * ∫ s, Real.exp (β * exposure U b i σ s) * M.prob s z ∂sphereLaw N := by
  have h (s : Spin N) : |β * exposure U b i σ s| ≤ 6 * β := by
    rw [abs_mul, abs_of_nonneg hb, mul_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_exposure U b i σ s) hb
  exact M.leak z (fun s => Real.exp (β * exposure U b i σ s))
    (continuous_const.mul (Continuous.uncurry_left σ (continuous_exposure U b i))).rexp
    (fun s => Real.exp_le_exp.mpr (abs_le.mp (h s)).1)
    (fun s => Real.exp_le_exp.mpr (abs_le.mp (h s)).2)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

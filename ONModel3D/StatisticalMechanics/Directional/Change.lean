module

public import ONModel3D.StatisticalMechanics.Directional.Exception
public import ONModel3D.StatisticalMechanics.Directional.Quotient
public import ONModel3D.StatisticalMechanics.Directional.Comparison
public import ONModel3D.StatisticalMechanics.Directional.Continuity
public import ONModel3D.StatisticalMechanics.Directional.Oscillation
import NonGaussianQFT.Deletion.DSSInfluence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Transfer the two oscillation bounds through one change of an
exterior bond. The two hypotheses use a common upper bound for
the maximum in ising-ii/random.md, lines 93–106. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}

structure Control (w : M.Letter) (f : Spin N → ℝ) (r : ℝ) : Prop where
  on_good : ∀ s ∈ M.good w, ∀ t ∈ M.good w, |f s - f t| ≤ r
  on_all : ∀ s t, |f s - f t| ≤ r / Real.sqrt M.alpha

theorem sqrt_pos : 0 < Real.sqrt M.alpha := Real.sqrt_pos.mpr M.alpha_pos

theorem cost_coeff (hb : 0 ≤ β) (z : M.Record) (i j : Site) :
    3 * Real.sqrt M.alpha ≤ M.coeff z i j := by
  rw [coeff,M.bond_eq]
  exact le_add_of_nonneg_left
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.tanh_nonneg_of_nonneg
      (M.cost_nonneg hb _ _))

theorem change (hb : 0 ≤ β) (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (hf : Continuous F) {r : ℝ} (hr : 0 ≤ r)
    (h : M.Control (z i) (M.pinned U z b σ F i) r) (j : Site) (s t : Spin N) :
    |M.mean U z (Function.update b (i,j) s) σ F -
      M.mean U z (Function.update b (i,j) t) σ F| ≤ 3*r := by
  rw [M.marginal_mean hi _ _ _ hf,M.marginal_mean hi _ (Function.update b (i,j) t) _ hf,
    M.pinned_update, M.pinned_update]
  have hc : Continuous (M.pinned U z b σ F i) := M.continuous_pinned U z b σ i hf
  have hd := div_nonneg hr M.sqrt_pos.le
  refine (Density.compare _ _ (M.good_measurable (z i)) M.alpha_lt
    (M.marginal_leak hb hi z _ σ) (M.marginal_leak hb hi z _ σ)
    hc hd h.on_good h.on_all).trans ?_
  simpa only [mul_div_cancel₀ _ M.sqrt_pos.ne', max_self] using oscillation_step
    (g := r) M.alpha_lt.le hd

theorem change_good (hb : 0 ≤ β) (hi : i ∈ U) (hj : j ∈ outside U i)
    (z : M.Record) (b : Boundary N) (σ : SpinConfiguration N) (hf : Continuous F)
    {r : ℝ} (hr : 0 ≤ r) (h : M.Control (z i) (M.pinned U z b σ F i) r)
    {s t : Spin N} (hs : s ∈ M.good (z j)) (ht : t ∈ M.good (z j)) :
    |M.mean U z (Function.update b (i,j) s) σ F -
      M.mean U z (Function.update b (i,j) t) σ F| ≤ M.coeff z j i * r := by
  rw [M.marginal_mean hi _ _ _ hf,M.marginal_mean hi _ (Function.update b (i,j) t) _ hf,
    M.pinned_update,M.pinned_update]
  have hc : Continuous (M.pinned U z b σ F i) := M.continuous_pinned U z b σ i hf
  refine (Density.compare_tanh _ _ (M.good_measurable (z i)) M.alpha_lt
    (M.marginal_leak hb hi z _ σ) (M.marginal_leak hb hi z _ σ)
    hc (div_nonneg hr M.sqrt_pos.le) h.on_good h.on_all hr
    (M.cost_nonneg hb (z j) (z i)) ?_).trans ?_
  · intro x hx y hy
    rw [M.marginal_ratio hi hj,M.marginal_ratio hi hj]
    exact M.ratio_le hb hs ht hx hy
      (div_nonneg (M.normal_pos _ _ _ _).le (M.normal_pos _ _ _ _).le)
  · rw [coeff,M.bond_eq,add_mul]
    apply add_le_add le_rfl
    have he : 2 * M.alpha * (r / Real.sqrt M.alpha) = 2 * Real.sqrt M.alpha * r := by
      rw [← mul_div_assoc,div_eq_iff M.sqrt_pos.ne']
      linear_combination -2 * r * (Real.sq_sqrt M.alpha_pos.le)
    rw [he]
    gcongr
    norm_num

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end

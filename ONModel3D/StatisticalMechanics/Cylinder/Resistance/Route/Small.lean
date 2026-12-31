module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Sparse
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Heap
import Mathlib.Tactic

/-! A failure of sparsity forces a small product on the entire fixed
cube. The period map only needs to be injective on this cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Finset
open Sign (interaction axis conduct weight_anti)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {N : ℕ+} {β h t : ℝ} {p : Site →+ T} {H : ℕ}

private theorem small_square (hβ : 0 < β) (hh : 0 < h) (hu : h ≤ 1)
    (ht : Real.exp (-(t/2)) ≤ coef β * h^2) (σ : T → Spin N) (j : T)
    (hj : conduct β p h σ j j < Real.exp (-t)) :
    (|axis σ| j)^2 < Real.exp (-(t/4)) := by
  have hx : |axis σ| ≤ 1 := fun i => FixedCenter.Moderate.Site.abs_spin_le (σ i) 0
  have he := diagonal hβ p hh hu (abs_nonneg _) hx j
  rw [Sign.M_abs] at he
  by_contra! hk
  apply hj.not_ge
  refine le_trans ?_ he
  have hm := mul_le_mul ht (pow_le_pow_left₀ (Real.exp_pos _).le hk 2)
    (sq_nonneg _) (mul_nonneg (coef_pos β).le (sq_nonneg _))
  rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add] at hm
  refine (le_of_eq ?_).trans hm
  congr 1
  push_cast
  ring

theorem small_weight (hβ : 0 < β) (hh : 0 < h) (hu : h ≤ 1)
    (hp : Set.InjOn p (box (5*H) : Set Site)) (hH : 256 < H)
    (ht : 0 < t) (hb : Real.exp (-(t/2)) ≤ coef β * h^2) (i : T) (σ : T → Spin N)
    (hs : ¬ Geometry.Sparse H (fun u => conduct β p h σ (i+p u) (i+p u)) (Real.exp (-t))) :
    Sign.weight |axis σ| ((box (5*H)).image (fun u => i+p u)) < Real.exp (-(64*t)) := by
  let f (u : Site) := i + p u
  let B := (box (5*H)).filter fun u => conduct β p h σ (f u) (f u) < Real.exp (-t)
  have hB : B ⊆ box (5*H) := filter_subset _ _
  have hi : Set.InjOn f (B : Set Site) :=
    fun _ ha _ hb he => hp (hB ha) (hB hb) (add_left_cancel he)
  have hc : (256:ℝ) < (B.image f).card := by
    rw [card_image_of_injOn hi]
    exact_mod_cast (hH.trans_le (le_of_not_gt hs) : 256 < B.card)
  have hx : |axis σ| ≤ 1 := fun j => FixedCenter.Moderate.Site.abs_spin_le (σ j) 0
  refine lt_of_le_of_lt (weight_anti (abs_nonneg _) hx
    (image_subset_image hB : B.image f ⊆ _)) ?_
  have hw : Sign.weight |axis σ| (B.image f) ≤ ∏ _j ∈ B.image f, Real.exp (-(t/4)) := by
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j hj => ?_)
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hj
    exact (small_square hβ hh hu hb σ (f u) (mem_filter.mp hu').2).le
  refine hw.trans_lt ?_
  rw [prod_const, ← Real.exp_natCast_mul, Real.exp_lt_exp]
  linarith only [mul_pos (sub_pos.mpr hc) ht]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end

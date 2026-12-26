module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Ordinary
import Mathlib.Tactic.Positivity

/-! Both ordinary factors in one conditional density. The second is read
at the complementary share. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Real Set

local notation "U" => Set.Icc (0 : ℝ) 1

theorem flip_mem {x : ℝ} (hx : x ∈ U) : 1 - x ∈ U :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem Regular.reflect {g g' : ℝ → ℝ} (h : Regular g g') :
    Regular (fun x => g (1-x)) (fun x => -g' (1-x)) := by
  have hm : MapsTo (fun x => 1-x) U U := fun _ hx => flip_mem hx
  refine ⟨(h.slope.comp (by fun_prop) hm).neg, fun x hx => ?_⟩
  have he : HasDerivWithinAt (fun x => 1-x) (-1) U x := by
    simpa using ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt (s := U)
  exact ((h.deriv _ (flip_mem hx)).comp x he hm).congr_deriv (by ring)

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E)
  {w : V → ℝ}

def product (w : V → ℝ) (r : ℝ) := S.den w r * S.den (S.d-w) (1-r)

def score (w : V → ℝ) (r : ℝ) := S.grad 0 w r - S.grad 0 (S.d-w) (1-r)

theorem score_cont (w : V → ℝ) : Continuous (S.score w) :=
  (S.grad_cont _ _).sub ((S.grad_cont _ _).comp (continuous_const.sub continuous_id))

theorem product_pos (w : V → ℝ) (x : ℝ) : 0 < S.product w x :=
  mul_pos (S.den_pos _ _) (S.den_pos _ _)

theorem product_deriv (w : V → ℝ) :
    (fun x => S.score w x * S.product w x) =
      fun x => S.grad 0 w x * S.den w x * S.den (S.d - w) (1-x) +
        S.den w x * (-(S.grad 0 (S.d-w) (1-x) * S.den (S.d-w) (1-x))) := by
  funext x
  unfold score product
  ring

theorem product_regular (hw : w ∈ Icc 0 S.d) :
    Regular (S.product w) (fun x => S.score w x * S.product w x) := by
  rw [S.product_deriv]
  exact (S.den_regular hw).mul (S.den_regular (S.complement hw)).reflect

theorem product_bound (hw : w ∈ Icc 0 S.d) {r : ℝ} (hr : r ∈ U) :
    1 ≤ S.product w r ∧ S.product w r ≤ majorant S.D ^ 2 := by
  obtain ⟨h1,h2,_⟩ := S.den_bound hw hr
  obtain ⟨h3,h4,_⟩ := S.den_bound (S.complement hw) (flip_mem hr)
  rw [sq]
  exact ⟨one_le_mul_of_one_le_of_one_le h1 h3, mul_le_mul h2 h4
    (S.den_pos _ _).le (zero_le_one.trans (majorant_ge _))⟩

theorem product_slope_bound (hw : w ∈ Icc 0 S.d) (x : ℝ) (hx : x ∈ U) :
    1 ≤ S.product w x ∧ S.product w x ≤ ceiling S.D ∧ |S.score w x * S.product w x| ≤ ceiling S.D := by
  obtain ⟨hl,hu⟩ := S.product_bound hw hx
  refine ⟨hl,hu.trans (majorant_pow_le _ (by decide)),?_⟩
  obtain ⟨h1,h2⟩ := S.den_abs hw hx
  obtain ⟨h3,h4⟩ := S.den_abs (S.complement hw) (flip_mem hx)
  have h := zero_le_one.trans (majorant_ge S.D)
  have hi := congrFun (S.product_deriv w) x
  rw [hi]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (S.den w x), abs_neg]
  exact (add_le_add (mul_le_mul h2 h3 (abs_nonneg _) h) (mul_le_mul h1 h4 (abs_nonneg _) h)).trans
    ((show majorant S.D * majorant S.D + majorant S.D * majorant S.D =
      2 * majorant S.D ^ 2 by ring).trans_le (ceiling_ge (by norm_num) (by decide)))

theorem product_approx (hw : w ∈ Icc 0 S.d) (K : ℕ) :
    Approx (K+K) (6 * majorant S.D ^ 2 * exp (-K)) (S.product w)
      (fun x => S.score w x * S.product w x) := by
  have hb := zero_le_one.trans (majorant_ge S.D)
  have he : majorant S.D * exp (-K) ≤ majorant S.D :=
    mul_le_of_le_one_right hb (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg K)))
  have ht := (S.den_approx hw K).mul (S.den_approx (S.complement hw) K).reflect hb he
    (fun _ hx => S.den_abs hw hx)
    (fun x hx => by rw [abs_neg]; exact S.den_abs (S.complement hw) (flip_mem hx))
  rw [S.product_deriv]
  exact ht.mono le_rfl (by exact le_of_eq (by ring))

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end

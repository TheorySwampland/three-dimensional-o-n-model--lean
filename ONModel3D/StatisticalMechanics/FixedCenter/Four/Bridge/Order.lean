module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Model

/-! The coefficients of the auxiliary matrix are nonnegative.
Increasing a nonnegative auxiliary table can only increase its entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge

open Finset
open Wick (mass through)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f : (V → SpinSpace N) → ℝ} {s w : V → ℝ}

theorem M_nonneg (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
    (hw : ∀ i, 0 ≤ w i) (i j : V) : 0 ≤ M J h f b w i j :=
  sum_nonneg fun k _ => mul_nonneg (hw k) (sum_nonneg fun l _ =>
    mul_nonneg (hw l) (coefficient_nonneg hJ hJ₀ hf hf₀ hb hB i j k l 1))

theorem M_mono (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
    {u : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, u i ≤ w i) (i j : V) :
    M J h f b u i j ≤ M J h f b w i j := by
  have hc := coefficient_nonneg hJ hJ₀ hf hf₀ hb hB i j
  refine sum_le_sum fun k _ => mul_le_mul (hw k) ?_ ?_ ((hu k).trans (hw k))
  · exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hw l) (hc k l _)
  · exact sum_nonneg fun l _ => mul_nonneg (hu l) (hc k l _)

theorem M_ge (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (ha : Pair.Flat a f) (hb : Pair.Flat b f)
    (hB : ∀ i, h i b = 0) (hA : ∀ i, 0 ≤ h i a) (hw : ∀ i, h i a ≤ w i) (i j : V) :
    mass J h (fun y => f y * (y i a * y j a - y i b * y j b)) 1 ≤ M J h f b w i j := by
  rw [← M_field hJ hf ha hb hB]
  exact M_mono hJ hJ₀ hf hf₀ hb hB hA hw i j

theorem M_term (hJ : ∀ i j, J i j = J j i) (hJ₀ : ∀ i j, 0 ≤ J i j)
    (hf : ContDiff ℝ 1 f) (hf₀ : ∀ y, 0 ≤ f y) (hb : Pair.Flat b f) (hB : ∀ i, h i b = 0)
    (hw : ∀ i, 0 ≤ w i) (i j l : V) :
    w l * (∑ k, w k * through J h (fun y => f y * y l b * y j b) i k 1) ≤ M J h f b w i j := by
  have hc := coefficient_nonneg hJ hJ₀ hf hf₀ hb hB i j
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm (w l)]
  have he : (fun y => f y * y l b * y j b) = fun y => f y * y j b * y l b :=
    funext fun _ => mul_right_comm _ _ _
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun t => w t * through J h (fun y => f y * y j b * y t b) i k 1)
      (fun t _ => mul_nonneg (hw t) (hc k t 1)) (mem_univ l)) (hw k)

namespace Model

theorem M_nonneg (A : Model J h f b d s) (hw : ∀ i, 0 ≤ w i) (i j : V) :
    0 ≤ M J h f b w i j :=
  Bridge.M_nonneg A.symm A.ferro A.smooth A.nonneg A.flat A.free hw i j

theorem M_ge (A : Model J h f b d s) (ha : Pair.Flat a f)
    (hA : ∀ i, 0 ≤ h i a) (hw : ∀ i, h i a ≤ w i) (i j : V) :
    mass J h (fun y => f y * (y i a * y j a - y i b * y j b)) 1 ≤ M J h f b w i j :=
  Bridge.M_ge A.symm A.ferro A.smooth A.nonneg ha A.flat A.free hA hw i j

end Model

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge
end

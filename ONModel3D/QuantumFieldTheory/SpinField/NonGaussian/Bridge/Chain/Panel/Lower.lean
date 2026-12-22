module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Portion

/-! Bound the price of inserting the additional chain. The only losses are the idle marginal and the full time product against the vacuum deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

namespace Trial
variable (A : Trial J)
theorem cleared_le (k : ℕ) (U S : Finset J) :
    ENNReal.ofReal (A.cleared k U * A.read S 1) ≤
      A.portion k U S + ENNReal.ofReal (A.remainder (k+1) U S) := by
  let B := A.read S 1
  let g := A.graph
  let P := weighted g A.W S
  let L := fun r => Z g r * ENNReal.ofReal (B-A.read S r)
  let H := fun r => Z g r * ENNReal.ofReal B
  have hP : Measurable P := measurable_weighted ..
  have hc : Continuous (fun r => B-A.read S r) := continuous_const.sub (continuous_background ..)
  have hL : Measurable L := (measurable_Z _).mul hc.measurable.ennreal_ofReal
  have hb : 0 ≤ B := background_nonneg _ A.double _ _
  have hl (r) (_ : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ B-A.read S r :=
    sub_nonneg.mpr (background_mono _ A.double _ hu)
  have he (r : ↥A.box → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) : H r = P r + L r := by
    dsimp only [H,P,weighted,L,read]
    rw [← mul_add,← ENNReal.ofReal_add (background_nonneg _ A.double _ r) (hl _ hr hu),
      add_sub_cancel]
  have ha (r : ↥A.box → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
      Z g r * ENNReal.ofReal (family g A.w k r * B) =
        iterate A.kernel k P r + iterate A.kernel k L r := by
    rw [ENNReal.ofReal_mul (family_nonneg g A.ordinary ..),← mul_assoc,mul_comm _ (ENNReal.ofReal B)]
    have ht : iterate A.kernel k (Z g) r = Z g r * ENNReal.ofReal (family g A.w k r) :=
      iterate_eq _ A.ordinary k hr hu
    rw [← ht,← Marks.iterate_scale _ _ (measurable_Z _) _ _,← Marks.iterate_add _ _ hP]
    exact Marks.iterate_congr _ _ hr fun u h₀ h₁ =>
      (mul_comm ..).trans (he _ h₀ (h₁.trans hu))
  have hh := Marks.congr (A.tagged U) zero_le_one ha
  rw [act_add _ (measurable_iterate _ hP k)] at hh
  have ht := Marks.marked_cost A.graph A.ordinary A.double U
    (f := fun r => family g A.w k r * B) ((continuous_family ..).mul continuous_const)
    (fun _ _ _ => mul_nonneg (family_nonneg g A.ordinary ..) hb)
  simp_rw [← mul_assoc,integral_mul_const] at ht
  rw [← show _ = ENNReal.ofReal (A.cleared k U * A.read S 1) from ht,
    hh,ENNReal.add_div,remainder,Marks.cost_eq g A.ordinary _ A.double U hc hl]
  exact add_le_add le_rfl (ENNReal.div_le_div_right
    (Marks.last_le A.kernel (Marks.coeff A.W) k U L 1) _)

theorem portion_lower (k : ℕ) (S : Finset J) :
    (∑ U ∈ S.powerset, (A.cleared k U * A.read (S \ U) 1 -
      A.remainder (k+1) U (S \ U))) ≤ A.extra k S := by
  rw [A.extra_real]
  refine Finset.sum_le_sum fun U hu => ?_
  have ht : A.portion k U (S \ U) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [← A.extra_eq];exact ENNReal.ofReal_ne_top)
      (Finset.single_le_sum (f := fun U => A.portion k U (S \ U)) (fun _ _ => zero_le) hu)
  have hn : 0 ≤ A.remainder (k+1) U (S \ U) :=
    Marks.integral_nonneg _ _ _ fun _ _ hr => mul_nonneg (Marks.total_nonneg A.double _ hr)
      (sub_nonneg.mpr (background_mono _ A.double _ hr))
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht,ENNReal.ofReal_ne_top⟩)
    (A.cleared_le k U (S \ U))
  rw [ENNReal.toReal_add ht ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hn] at he
  have hc : 0 ≤ A.cleared k U := Marks.integral_nonneg _ _ _ fun r _ hr =>
    mul_nonneg (Marks.total_nonneg A.double U hr) (family_nonneg _ A.ordinary _ r)
  rw [ENNReal.toReal_ofReal (mul_nonneg hc (background_nonneg _ A.double _ _))] at he
  exact sub_le_iff_le_add.mpr he
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end

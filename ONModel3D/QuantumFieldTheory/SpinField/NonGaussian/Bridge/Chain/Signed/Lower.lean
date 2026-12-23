module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Action

/-! Read several further chains after a fixed number of ordinary ones. Moving the marked chains to the front bounds the loss by cleared time moments and by the vacuum deficits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Filter Set
open scoped ENNReal Topology
open LeeYang.Truncation Panel
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Trial
variable (A : Trial J)

abbrev kernel := mix A.graph A.w A.w

/-- The reading of a further chains in the graph left by the first k chains. -/
def extra (a k : ℕ) (S : Finset J) := ∫ r, A.joint a S r ∂A.law k

def cleared (a k : ℕ) (U : Finset J) :=
  ∫ r, A.product U r * family A.graph A.w k r ∂A.law a

def portion (a k : ℕ) (U S : Finset J) :=
  Marks.counted A.kernel (Marks.coeff A.W) a U
    (iterate A.kernel k (weighted A.graph A.W S)) 1 / Z A.graph 1

theorem extra_nonneg (a k : ℕ) (S : Finset J) : 0 ≤ A.extra a k S :=
  Marks.integral_nonneg _ _ _ fun _ hr _ => mixed_nonneg _ A.ordinary _ A.double S hr

theorem extra_bound (a k : ℕ) (S : Finset J) : A.extra a k S ≤ A.joint a S 1 := by
  have hi := Marks.ensemble_finite A.graph A.ordinary k
  have hu := integral_mono_ae (Marks.ensemble_integrable _ A.ordinary k
    (mixed_cont A.graph A.w a A.W S)) (integrable_const (A.joint a S 1))
    ((Marks.ensemble_bound A.graph A.w k).mono fun r hr =>
      mixed_mono _ A.ordinary _ A.double S hr.2)
  rw [integral_const,Marks.family_real _ A.ordinary,smul_eq_mul] at hu
  exact hu.trans (mul_le_of_le_one_left (mixed_nonneg _ A.ordinary _ A.double _ zero_le_one)
    (A.power_bound k).2)

theorem extra_eq (a k : ℕ) (S : Finset J) :
    ENNReal.ofReal (A.extra a k S) = ∑ U ∈ S.powerset, A.portion a k U (S \ U) := by
  let F := fun U => Marks.counted A.kernel (Marks.coeff A.W) a U (weighted A.graph A.W (S \ U))
  have hm (U) : Measurable (F U) := Marks.counted_measurable _ _ _ _ (measurable_weighted ..)
  have he : iterate A.kernel k
      (fun r => Z A.graph r * ENNReal.ofReal (A.joint a S r)) 1 =
      iterate A.kernel k (fun r => ∑ U ∈ S.powerset, F U r) 1 :=
    Marks.iterate_congr _ _ zero_le_one fun _ hr _ => action_many _ A.ordinary A.double _ _ hr
  rw [extra,law,Marks.integral_eq _ A.ordinary _ (mixed_cont ..)
    (fun _ hr _ => mixed_nonneg _ A.ordinary _ A.double _ hr)]
  change iterate A.kernel k
    (fun r => Z A.graph r * ENNReal.ofReal (A.joint a S r)) 1 / Z A.graph 1 = _
  rw [he,Marks.iterate_sum _ _ _ (f := F) (fun U _ => hm U),div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold F
  rw [portion,counted_iterate _ _ _ _ _ _ (measurable_weighted ..),div_eq_mul_inv]

theorem portion_top (a k : ℕ) {U S : Finset J} (hu : U ∈ S.powerset) :
    A.portion a k U (S \ U) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [← A.extra_eq];exact ENNReal.ofReal_ne_top)
    (Finset.single_le_sum (f := fun U => A.portion a k U (S \ U)) (fun _ _ => zero_le) hu)

theorem cleared_le (a k : ℕ) (U S : Finset J) :
    ENNReal.ofReal (A.cleared a k U * A.read S 1) ≤
      A.portion a k U S + ENNReal.ofReal (A.remainder (a+k) U S) := by
  let B := A.read S 1
  let g := A.graph
  let P := weighted g A.W S
  let L := fun r => Z g r * ENNReal.ofReal (B-A.read S r)
  let v := Marks.coeff A.W
  have hP : Measurable P := measurable_weighted ..
  have hc : Continuous (fun r => B-A.read S r) := continuous_const.sub (continuous_background ..)
  have hL : Measurable L := (measurable_Z _).mul hc.measurable.ennreal_ofReal
  have hb : 0 ≤ B := Panel.background_nonneg _ A.double _ _
  have hl (r) (_ : 0 ≤ r) (hu : r ≤ 1) : 0 ≤ B-A.read S r :=
    sub_nonneg.mpr (background_mono _ A.double _ hu)
  have he (r : A.I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
      Z g r * ENNReal.ofReal B = P r + L r := by
    dsimp only [P,weighted,L,read]
    rw [← mul_add,← ENNReal.ofReal_add (Panel.background_nonneg _ A.double _ r) (hl _ hr hu),
      add_sub_cancel]
  have ha (r : A.I → ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
      Z g r * ENNReal.ofReal (family g A.w k r * B) =
        iterate A.kernel k P r + iterate A.kernel k L r := by
    rw [ENNReal.ofReal_mul (family_nonneg g A.ordinary ..),← mul_assoc,mul_comm _ (ENNReal.ofReal B)]
    have ht : iterate A.kernel k (Z g) r = Z g r * ENNReal.ofReal (family g A.w k r) :=
      iterate_eq _ A.ordinary k hr hu
    rw [← ht,← Marks.iterate_scale _ _ (measurable_Z _) _ _,← Marks.iterate_add _ _ hP]
    exact Marks.iterate_congr _ _ hr fun u h₀ h₁ => (mul_comm ..).trans (he _ h₀ (h₁.trans hu))
  have hcost := Marks.cost_eq g A.ordinary a A.double U
    (f := fun r => family g A.w k r * B) ((continuous_family ..).mul continuous_const)
    (fun _ _ _ => mul_nonneg (family_nonneg g A.ordinary ..) hb)
  simp_rw [← mul_assoc,integral_mul_const] at hcost
  have hf : Measurable fun r => Z g r * ENNReal.ofReal (family g A.w k r * B) :=
    (measurable_Z _).mul ((continuous_family g A.w k).mul continuous_const).measurable.ennreal_ofReal
  rw [show ENNReal.ofReal (A.cleared a k U * A.read S 1) = _ from hcost,
    Marks.counted_eq _ _ _ _ hf zero_le_one]
  have hm : Measurable fun r => Marks.price v U 1 r * iterate A.kernel k P r :=
    (Marks.measurable_price v U 1).mul (measurable_iterate _ hP k)
  have hs : iterate A.kernel a (fun r => Marks.price v U 1 r *
      (Z g r * ENNReal.ofReal (family g A.w k r * B))) 1 =
      Marks.counted A.kernel v a U (iterate A.kernel k P) 1 +
        iterate A.kernel a (fun r => Marks.price v U 1 r * iterate A.kernel k L r) 1 := by
    rw [Marks.counted_eq _ _ _ _ (measurable_iterate _ hP k) zero_le_one,
      ← Marks.iterate_add _ _ hm]
    exact Marks.iterate_congr _ _ zero_le_one fun r hr hu => by
      rw [ha r hr hu]
      exact mul_add _ _ _
  rw [hs,ENNReal.add_div,remainder,Marks.cost_eq g A.ordinary _ A.double U hc hl,
    Marks.counted_eq _ _ _ _ hL zero_le_one,Marks.iterate_plus]
  refine add_le_add le_rfl (ENNReal.div_le_div_right ?_ _)
  refine Marks.iterate_below _ _ zero_le_one fun r hr hu => ?_
  rw [← Marks.iterate_scale _ _ hL]
  exact Marks.iterate_below _ _ hr fun u _ h => mul_le_mul_left (Finset.prod_le_prod fun j _ =>
    Finset.sum_le_sum fun i _ => mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left (h i) _)) _) _

theorem extra_lower (a k : ℕ) (S : Finset J) :
    (∑ U ∈ S.powerset, (A.cleared a k U * A.read (S \ U) 1 -
      A.remainder (a+k) U (S \ U))) ≤ A.extra a k S := by
  rw [← ENNReal.toReal_ofReal (A.extra_nonneg a k S),A.extra_eq,
    ENNReal.toReal_sum fun U hu => A.portion_top a k hu]
  refine Finset.sum_le_sum fun U hu => ?_
  have ht := A.portion_top a k hu
  have hn : 0 ≤ A.remainder (a+k) U (S \ U) :=
    Marks.integral_nonneg _ _ _ fun _ _ hr => mul_nonneg (Marks.total_nonneg A.double _ hr)
      (sub_nonneg.mpr (background_mono _ A.double _ hr))
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht,ENNReal.ofReal_ne_top⟩)
    (A.cleared_le a k U (S \ U))
  rw [ENNReal.toReal_add ht ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hn] at he
  have hc : 0 ≤ A.cleared a k U := Marks.integral_nonneg _ _ _ fun r _ hr =>
    mul_nonneg (Marks.total_nonneg A.double U hr) (family_nonneg _ A.ordinary _ r)
  rw [ENNReal.toReal_ofReal (mul_nonneg hc (Panel.background_nonneg _ A.double _ _))] at he
  exact sub_le_iff_le_add.mpr he

/-- The loss from the first k chains is a finite sum of cleared time errors and vacuum deficits. -/
theorem extra_loss (a k : ℕ) (S : Finset J) :
    A.joint a S 1 - A.extra a k S ≤ ∑ U ∈ S.powerset,
      ((A.moment a U - A.cleared a k U) * A.read (S \ U) 1 -
        A.remainder a U (S \ U) + A.remainder (a+k) U (S \ U)) := by
  rw [A.joint_sum]
  refine (sub_le_sub_left (A.extra_lower a k S) _).trans_eq ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U _ => by ring

omit [Fintype J] [DecidableEq J] in
theorem cleared_error (a k : ℕ) (U : Finset J) :
    |A.moment a U - A.cleared a k U| ≤
      Real.sqrt (A.time a (U.card*2)) * Real.sqrt (A.power a-A.power (a+k)) := by
  have hi := Marks.ensemble_finite A.graph A.ordinary a
  have hc := continuous_family A.graph A.w k
  have hh := Marks.test A.graph A.ordinary a A.double A.envelope U (B := 1)
    (f := fun r => 1 - family A.graph A.w k r) (continuous_const.sub hc) (fun r hr hu =>
      ⟨sub_nonneg.mpr (Marks.unit_family _ A.ordinary A.unit k hr hu),
        sub_le_self _ (family_nonneg _ A.ordinary ..)⟩)
  rw [integral_sub (integrable_const _) (Marks.ensemble_integrable _ A.ordinary a hc),
    integral_const,Marks.family_real _ A.ordinary,smul_eq_mul,mul_one,one_mul,
    Marks.marginal _ A.ordinary] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  have ht := Marks.ensemble_integrable A.graph A.ordinary a (Marks.total_cont A.W U 1)
  simp_rw [mul_sub,mul_one]
  exact (integral_sub ht (Marks.ensemble_integrable _ A.ordinary a
    ((Marks.total_cont A.W U 1).mul hc))).symm
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end

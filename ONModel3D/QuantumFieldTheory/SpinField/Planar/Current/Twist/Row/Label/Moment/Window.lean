module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! Summing a time insertion over the observation window. Products of
marks on distinct chains are bounded by their second moments, and those
second moments can pass across an unused chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

section

open MeasureTheory NonGaussian.Bridge Chain
open Marks (lag measurable_lag many many_eq counted_comm counted_measurable)
open scoped ENNReal

variable {I α : Type} [Fintype I] [DecidableEq I] (D : Finset α) (P : α → I)
    {q r : I → ℝ} {F : Reading I}

def window (x : I) : ℝ≥0∞ := ∑ i ∈ D, if x = P i then 1 else 0

theorem lag_sum (q r : I → ℝ) :
    lag (window D P) q r = ∑ i ∈ D, ENNReal.ofReal (q (P i) - r (P i)) := by
  simp only [lag,window,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [ite_mul]

theorem lag_clock (hr : r ≤ q) :
    lag (window D P) q r = ENNReal.ofReal (clock q D P r) := by
  rw [lag_sum,clock,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sub_nonneg.mpr (hr _))]

/-- A single chain bearing all the marks. -/
def weighted (b : Kernel I) (k : ℕ) (F : Reading I) :=
  many b (window D P) 1 k F

theorem measurable_weighted (b : Kernel I) (k : ℕ) (hf : Measurable F) :
    Measurable (weighted D P b k F) := counted_measurable _ _ _ _ hf

theorem weighted_eq (b : Kernel I) (k : ℕ) (hf : Measurable F) (hq : 0 ≤ q) :
    weighted D P b k F q = act b (fun r => lag (window D P) q r ^ k * F r) q :=
  many_eq b _ 1 k hf hq

theorem weighted_comm (b c : Kernel I) (k : ℕ) (hf : Measurable F) :
    act c (weighted D P b k F) = weighted D P b k (act c F) :=
  counted_comm _ _ _ _ _ hf

theorem weighted_one (b : Kernel I) (hf : Measurable F) (hq : 0 ≤ q) :
    weighted D P b 1 F q = ∑ i ∈ D, timed (P i) b F q := by
  rw [weighted_eq D P b _ hf hq]
  simp only [pow_one,lag_sum,Finset.sum_mul]
  exact Marks.act_sum b D (f := fun i => spend (P i) (q (P i)) F)
    (fun _ _ => measurable_spend _ _ hf) q

theorem weighted_pair (b c : Kernel I) (hf : Measurable F) (hq : 0 ≤ q) :
    weighted D P b 1 (weighted D P c 1 F) q =
      ∑ i ∈ D, ∑ j ∈ D, timed (P i) b (timed (P j) c F) q := by
  have ht (j : α) : Measurable (timed (P j) c F) := by
    rw [timed_eq _ _ hf]
    exact measurable_act _ (measurable_primitive _ hf)
  rw [weighted_one D P b (measurable_weighted D P c 1 hf) hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let W (j : α) := spend (P i) (q (P i)) (timed (P j) c F)
  have hm (j : α) : Measurable (W j) := measurable_spend _ _ (ht j)
  refine Eq.trans ?_ (Marks.act_sum b D (f := W) (fun j _ => hm j) q)
  refine Marks.congr b hq fun r hr _ => ?_
  simp only [W,spend,weighted_one D P c hf hr,Finset.mul_sum]

omit [Fintype I] [DecidableEq I] in
theorem mixed_le (x y z : ℝ≥0∞) : x * (y * z) ≤ x^2 * z + y^2 * z := by
  rw [← mul_assoc,sq,sq]
  rcases le_total x y with h|h
  · exact (mul_le_mul_left (mul_le_mul_left h _) _).trans le_add_self
  exact (mul_le_mul_left (mul_le_mul_right h _) _).trans le_self_add

private theorem mixed_inner (c : Kernel I) (hf : Measurable F) (hr : 0 ≤ r) (x : ℝ≥0∞) :
    x * weighted D P c 1 F r ≤ x^2 * act c F r + weighted D P c 2 F r := by
  rw [weighted_eq D P c 1 hf hr,weighted_eq D P c 2 hf hr]
  simp only [pow_one]
  rw [← act_scale c (F := fun s => lag (window D P) r s * F s)
    ((measurable_lag _ _).mul hf),← act_scale c hf,
    ← act_add c (F := fun s => x^2 * F s) (hf.const_mul _)]
  exact Marks.below _ hr fun _ _ _ => mixed_le ..

theorem weighted_square (b c : Kernel I) (hf : Measurable F) (hq : 0 ≤ q) :
    weighted D P b 1 (weighted D P c 1 F) q ≤
      weighted D P b 2 (act c F) q + weighted D P c 2 (act b F) q := by
  rw [weighted_eq D P b 1 (measurable_weighted D P c 1 hf) hq,
    weighted_eq D P b 2 (measurable_act c hf) hq,← weighted_comm D P c b 2 hf,
    ← act_add b (F := fun r => lag (window D P) q r ^ 2 * act c F r)
      (((measurable_lag _ _).pow_const 2).mul (measurable_act c hf))]
  simp only [pow_one]
  exact Marks.below _ hq fun _ hr _ => mixed_inner D P c hf hr _

end

section
open MeasureTheory NonGaussian.Bridge Chain
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (D : Finset α) (P : α → I)
    (y v a b x z : I)

theorem weighted_read (k : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    weighted D P (bare G y a) k (act (bare G v b) (Z G)) q =
      Z G q * ENNReal.ofReal (attach G q y v a b (fun r => (clock q D P r)^k)) := by
  rw [weighted_eq D P _ _ (measurable_act _ (measurable_Z G)) hq]
  refine Eq.trans ?_ (read_end G y a hq hu (A := fun r =>
    Z G r * ENNReal.ofReal ((clock q D P r)^k * response G r v b))
    (((continuous_clock q D P).pow k).mul (continuous_response G v b))
    (fun r _ hr => mul_nonneg (pow_nonneg (clock_nonneg D P hr) k) (response_nonneg ..))
    (fun _ _ _ => rfl))
  refine Marks.congr _ hq fun r hr ht => ?_
  rw [read_simple G v b hr,lag_clock D P ht,ENNReal.ofReal_mul
    (pow_nonneg (clock_nonneg D P ht) k), ENNReal.ofReal_pow (clock_nonneg D P ht),mul_left_comm]

theorem rejoin {F : Reading I} (hm : Measurable F) :
    act (bare G y x) (act (bare G x a) F) = timed x (bare G y a) F := by
  rw [Site.bare_flip G y x (measurable_act _ hm),Signed.two_legs G y a x hm]

theorem rejoin_one :
    act (bare G y x) (act (bare G v b) (act (bare G x a) (Z G))) =
      timed x (bare G y a) (act (bare G v b) (Z G)) := by
  rw [act_comm (bare G v b) (bare G x a) (measurable_Z G),
    rejoin G y a x (measurable_act _ (measurable_Z G))]

theorem rejoin_other :
    act (bare G y a) (act (bare G v z) (act (bare G z b) (Z G))) =
      timed z (bare G v b) (act (bare G y a) (Z G)) := by
  rw [rejoin G v b z (measurable_Z G), timed_comm _ _ _ (measurable_Z G)]

theorem rejoin_two :
    act (bare G y x) (act (bare G v z) (act (bare G x a) (act (bare G z b) (Z G)))) =
      timed x (bare G y a) (timed z (bare G v b) (Z G)) := by
  rw [act_comm (bare G v z) (bare G x a) (measurable_act _ (measurable_Z G)),
    rejoin G y a x (measurable_act _ (measurable_act _ (measurable_Z G))),
    rejoin G v b z (measurable_Z G)]

theorem rejoin_sum (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, act (bare G y (P i)) (act (bare G v b) (act (bare G (P i) a) (Z G))) q) =
      Z G q * ENNReal.ofReal (attach G q y v a b (clock q D P)) := by
  simp only [rejoin_one]
  rw [← weighted_one D P _ (measurable_act _ (measurable_Z G)) hq,
    weighted_read G D P y v a b 1 hq hu]
  simp only [pow_one]

theorem rejoin_sum_two (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ i ∈ D, ∑ j ∈ D, act (bare G y (P i)) (act (bare G v (P j))
      (act (bare G (P i) a) (act (bare G (P j) b) (Z G)))) q) ≤
      Z G q * ENNReal.ofReal (attach G q y v a b (fun r => (clock q D P r)^2)) +
      Z G q * ENNReal.ofReal (attach G q v y b a (fun r => (clock q D P r)^2)) := by
  simp only [rejoin_two]
  rw [← weighted_pair D P _ _ (measurable_Z G) hq,
    ← weighted_read G D P y v a b 2 hq hu, ← weighted_read G D P v y b a 2 hq hu]
  exact weighted_square D P _ _ (measurable_Z G) hq

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing unused positive legs while retaining an arbitrary sector on the
unobserved graph. A paired leg is charged at its actual three-site response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain Sector
open Signed (seen measurable_seen follow seen_comm)
open Occupation (unit)
open Scaling.Thermal.Length.Arrival (four)
open scoped ENNReal

section
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (y v : I)

theorem draw (hq : 0 ≤ q) (p n : I → ℕ) :
    seen G (p + unit v + unit y) n q =
      ∑ a, ∑ b, (n a * (n - unit a) b : ℕ) * act (bare G y a)
        (act (bare G v b) (seen G p (n - unit a - unit b))) q := by
  change seen G (p + unit v + Pi.single y 1) n q = _
  rw [follow G hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  let H (b : I) : Reading I := act (bare G v b) (seen G p (n - unit a - unit b))
  have hm (b : I) : Measurable (H b) := measurable_act _ (measurable_seen ..)
  let K (b : I) : Reading I := fun r => (((n - unit a) b : ℕ) : ℝ≥0∞) * H b r
  have hk : act (bare G y a) (seen G (p + unit v) (n - unit a)) q =
      ∑ b, act (bare G y a) (K b) q :=
    (Marks.congr _ hq fun r hr _ => follow G hr v p (n - unit a)).trans
      (Marks.act_sum _ Finset.univ (f := K) (fun b _ => (hm b).const_mul _) q)
  change (n a : ℝ≥0∞) * act (bare G y a) (seen G (p + unit v) (n - unit a)) q = _
  rw [hk,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [act_scale _ (hm b),Nat.cast_mul,mul_assoc]

theorem draw_negative (hq : 0 ≤ q) (p n : I → ℕ) :
    seen G p (n + unit v + unit y) q =
      ∑ a, ∑ b, (p a * (p - unit a) b : ℕ) * act (bare G y a)
        (act (bare G v b) (seen G (p - unit a - unit b) n)) q := by
  rw [seen_comm,draw G y v hq]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [seen_comm]

theorem bundle_bound (L : List I) (c : ℝ≥0∞) (F : I → (I → ℕ) → ℝ≥0∞)
    (h : ∀ a R, L.Perm (a::R) → F a (bundle R) ≤ c) :
    (∑ a, (bundle L a : ℝ≥0∞) * F a (bundle L - unit a)) ≤ L.length * c := by
  have he : (L.length : ℝ≥0∞) = ∑ a, (bundle L a : ℝ≥0∞) := by
    rw [← Nat.cast_sum, bundle_sum]
  rw [he,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases Nat.eq_zero_or_pos (bundle L a) with ha | ha
  · rw [ha,Nat.cast_zero,zero_mul,zero_mul]
  obtain ⟨R,hp,he⟩ := bundle_take ha
  rw [he]
  exact mul_le_mul_right (h _ _ hp) _

theorem bound_draw (hq : 0 ≤ q) (L : List I) (n : I → ℕ) (c : ℝ≥0∞)
    (h : ∀ a b R, L.Perm (a::b::R) →
      act (bare G y a) (act (bare G v b) (seen G (bundle R) n)) q ≤ c) :
    seen G (bundle L) (n + unit v + unit y) q ≤
      L.length * ((((L.length-1 : ℕ) : ℝ≥0∞)) * c) := by
  rw [draw_negative G y v hq]
  simp only [Nat.cast_mul,mul_assoc,← Finset.mul_sum]
  refine bundle_bound L _ (fun a p => ∑ b, (p b : ℝ≥0∞) *
    act (bare G y a) (act (bare G v b) (seen G (p - unit b) n)) q) ?_
  intro a U hp
  rw [hp.length_eq,List.length_cons,Nat.add_sub_cancel]
  exact bundle_bound U _ (fun b p => act (bare G y a) (act (bare G v b) (seen G p n)) q)
    fun b R hr => h _ _ _ (hp.trans (hr.cons _))

end

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {A B K : ℝ} (x : I) (p : I → ℕ) (N : List I)

theorem trim_one (hq : 0 ≤ q) (hk : 0 ≤ K)
    (ha : ∀ a ∈ N, response G q x a ≤ A)
    (h : ∀ a W, N.Perm (a::W) → residual G q p (bundle W) ≤ K) :
    residual G q (p + unit x) (bundle N) ≤ N.length * (A * K) := by
  change residual G q (p + Pi.single x 1) (bundle N) ≤ _
  rw [extract G hq]
  have he : (N.length : ℝ) = ∑ a, (bundle N a : ℝ) := by
    rw [← Nat.cast_sum,bundle_sum]
  rw [he,Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases Nat.eq_zero_or_pos (bundle N a) with hz | hz
  · rw [hz,Nat.cast_zero,zero_mul,zero_mul]
  obtain ⟨W,hp,hw⟩ := bundle_take hz
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  change see G q x a (fun r => residual G r p (bundle N - unit a)) ≤ _
  rw [hw]
  calc
    _ ≤ see G q x a (fun _ => K) := see_mono G hq _ _ (continuous_residual ..) continuous_const
      fun r _ ht => (residual_mono G ht _ _).trans (h a W hp)
    _ ≤ _ := by
      rw [see_const G hq]
      exact mul_le_mul_of_nonneg_right (ha _ (bundle_pos hz)) hk

theorem bare_four (hq : 0 ≤ q) (hu : q ≤ 1) (y v a b : I) :
    act (bare G y a) (act (bare G v b) (Z G)) q ≤ Z G q * ENNReal.ofReal (four G y v a b q) := by
  rw [read_end G y a hq hu (continuous_response G v b)
    (fun _ _ _ => response_nonneg ..) (fun _ h _ => read_simple G v b h),pair_split G q y v a b hq]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (integral_nonneg fun _ => response_nonneg ..))) _

theorem bare_reduce (hq : 0 ≤ q) (y v a b : I) (F H : Reading I)
    (hm : Measurable H) (c : ℝ≥0∞) (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ c * H r) :
    act (bare G y a) (act (bare G v b) F) q ≤
      c * act (bare G y a) (act (bare G v b) H) q := by
  rw [← act_scale _ (measurable_act _ hm)]
  refine Marks.below _ hq fun r hr ht => ?_
  rw [← act_scale _ hm]
  exact Marks.below _ hr fun s hs hu => h s hs (hu.trans ht)

theorem trim_two (hq : 0 ≤ q) (hu : q ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hB : ∀ a b W, N.Perm (a::b::W) → four G x x a b q ≤ B)
    (h : ∀ a b W, N.Perm (a::b::W) → residual G q p (bundle W) ≤ K) :
    residual G q (p + unit x + unit x) (bundle N) ≤
      N.length * (((N.length-1 : ℕ) : ℝ) * (B * K)) := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  apply (ENNReal.mul_le_mul_iff_right (Z_pos G q).ne' (Z_top G q)).mp
  change seen G (p + unit x + unit x) (bundle N) q ≤ _
  rw [seen_comm]
  refine le_trans (bound_draw G x x hq N p
    (ENNReal.ofReal K * (Z G q * ENNReal.ofReal B)) ?_) ?_
  · intro a b W hp
    refine le_trans (bare_reduce G hq _ _ _ _ _ _ (measurable_Z G) (ENNReal.ofReal K) ?_) ?_
    · intro r _ ht
      rw [seen_comm,Signed.seen,Signed.lift,mul_comm (ENNReal.ofReal K)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        ((residual_mono G ht _ _).trans (h _ _ _ hp))) _
    exact mul_le_mul_right ((bare_four G hq hu _ _ _ _).trans
      (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB _ _ _ hp)) _)) _
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul hb,ENNReal.ofReal_natCast]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

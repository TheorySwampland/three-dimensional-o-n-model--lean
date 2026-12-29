module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Bracket the diagonal increment by moving one endpoint at a time.
On each step both frozen endpoints stay within the chosen offset
of the integration variable. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Real Set

variable {V W : ℝ → ℝ → ℝ} {G : ℝ → ℝ}

private theorem compare_diagonal
    (hs : ∀ x y, V x y = V y x)
    (hv : ∀ a b y, V b y - V a y =
      π/2 * (∫ v in a..b, G v) + π * (∫ v in a..b, W v y))
    (hg : ∀ a b, IntervalIntegrable G volume a b)
    (hw : ∀ a b y, IntervalIntegrable (fun v => W v y) volume a b)
    {a b δ : ℝ} (hab : a ≤ b) (hd : 0 < δ)
    {F : ℝ → ℝ} (hi : IntervalIntegrable F volume a b)
    (hf : ∀ v y, v - δ ≤ y → y ≤ v + δ → F v ≤ W v y) :
    π * (∫ v in a..b, G v) + 2*π * (∫ v in a..b, F v) ≤ V b b - V a a := by
  have step {l r : ℝ} (hlr : l ≤ r) (hle : r - l ≤ δ)
      (h : IntervalIntegrable F volume l r) :
      π * (∫ v in l..r, G v) + 2*π * (∫ v in l..r, F v) ≤ V r r - V l l := by
    have leg (y : ℝ) (hy : y ∈ Icc l r) :
        π * (∫ v in l..r, F v) ≤ π * (∫ v in l..r, W v y) := by
      refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on hlr h (hw l r y) fun v hv' =>
          hf v y ?_ ?_) pi_pos.le
      · linarith only [hv'.2,hy.1,hle]
      · linarith only [hv'.1,hy.2,hle]
    have hr := hv l r r
    rw [hs l r] at hr
    linarith only [hr,hv l r l,leg l ⟨le_rfl,hlr⟩,leg r ⟨hlr,le_rfl⟩]
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  replace hn := ((div_lt_iff₀ hd).mp hn).le
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact step hab (hn.trans hd.le) hi
  | succ n ih =>
    by_cases h : b - a ≤ δ
    · exact step hab h hi
    let c := b - δ
    have hac : a ≤ c := by unfold c; linarith only [h]
    have hcb : c ≤ b := sub_le_self b hd.le
    have hl : IntervalIntegrable F volume a c := hi.mono_set (by
      rw [uIcc_of_le hac,uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hcb)
    have hr : IntervalIntegrable F volume c b := hi.mono_set (by
      rw [uIcc_of_le hcb,uIcc_of_le hab]
      exact Icc_subset_Icc hac le_rfl)
    have hc : c - a ≤ (n:ℝ) * δ := by
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      unfold c
      linarith only [hn]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg a c) (hg c b),
      ← intervalIntegral.integral_add_adjacent_intervals hl hr]
    linarith only [ih hac hl hc,step hcb (by unfold c; linarith) hr]

theorem partition
    (hs : ∀ x y, V x y = V y x)
    (hv : ∀ a b y, V b y - V a y =
      π/2 * (∫ v in a..b, G v) + π * (∫ v in a..b, W v y))
    (hg : ∀ a b, IntervalIntegrable G volume a b)
    (hw : ∀ a b y, IntervalIntegrable (fun v => W v y) volume a b)
    (hm : ∀ v, Antitone (W v)) {a b δ : ℝ} (hab : a ≤ b) (hd : 0 < δ)
    (hi : IntervalIntegrable (fun v => W v (v+δ)) volume a b) :
    π * (∫ v in a..b, G v) + 2*π * (∫ v in a..b, W v (v+δ)) ≤ V b b - V a a :=
  compare_diagonal hs hv hg hw hab hd hi fun v _ _ hu => hm v hu

theorem partition_upper
    (hs : ∀ x y, V x y = V y x)
    (hv : ∀ a b y, V b y - V a y =
      π/2 * (∫ v in a..b, G v) + π * (∫ v in a..b, W v y))
    (hg : ∀ a b, IntervalIntegrable G volume a b)
    (hw : ∀ a b y, IntervalIntegrable (fun v => W v y) volume a b)
    (hm : ∀ v, Antitone (W v)) {a b δ : ℝ} (hab : a ≤ b) (hd : 0 < δ)
    (hi : IntervalIntegrable (fun v => W v (v-δ)) volume a b) :
    V b b - V a a ≤ π * (∫ v in a..b, G v) + 2*π * (∫ v in a..b, W v (v-δ)) := by
  have h := compare_diagonal (V := fun x y => -V x y) (W := fun v y => -W v y)
    (G := fun v => -G v) (fun x y => congrArg Neg.neg (hs x y))
    (fun l r y => by
      rw [intervalIntegral.integral_neg,intervalIntegral.integral_neg]
      linarith only [hv l r y])
    (fun l r => (hg l r).neg) (fun l r y => (hw l r y).neg) hab hd hi.neg
    (fun v _ hl _ => neg_le_neg (hm v hl))
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

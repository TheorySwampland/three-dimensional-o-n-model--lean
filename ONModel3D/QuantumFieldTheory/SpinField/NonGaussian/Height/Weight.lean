module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The single filtration of `growth/height.md` and `growth/stop.md`.
The word contains every lattice position, including the starting and final
vertices. Only selected segments appear in the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

open Budget MeasureTheory
open scoped ENNReal

/-- For fixed endpoint and spatial word, the event is a set of wave tables. -/
abbrev Event (I Ω : Type*) := Segment → I → List I → Set Ω

/-- The reserve is paid once per segment, even for a long segment with
several waves. -/
def reserve (a : ℝ) (s : Segment) : ℝ :=
  (2 : ℝ) ^ (-a * ((s.v : ℝ) - s.u))

open scoped Classical in
def retain (l : ℝ≥0∞) (E : Prop) : ℝ≥0∞ := if E then 1 else l

variable {I Ω : Type*} {a : ℝ} {L : List Segment} {s : Segment}
  {E : Event I Ω} {b : I} {w : List I} {ω : Ω} {i : ℕ}

theorem reserve_pos (a : ℝ) (s : Segment) : 0 < reserve a s :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem reserve_le_one (ha : 0 ≤ a) (hs : s.u ≤ s.v) : reserve a s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (sub_nonneg.mpr (Nat.cast_le.mpr hs)))

theorem reserve_of_length {k : ℕ} (hs : s.u + k = s.v) (a : ℝ) :
    reserve a s = (2 : ℝ) ^ (-a * k) := by
  rw [reserve, ← hs, Nat.cast_add, add_sub_cancel_left]

@[simp] theorem retain_of_mem {l : ℝ≥0∞} {P : Prop} (h : P) : retain l P = 1 := by
  simp [retain, h]

@[simp] theorem retain_of_notMem {l : ℝ≥0∞} {P : Prop} (h : ¬P) : retain l P = l := by
  simp [retain, h]

theorem retain_bounds {l : ℝ≥0∞} (hl : l ≤ 1) (P : Prop) :
    l ≤ retain l P ∧ retain l P ≤ 1 := by
  by_cases h : P <;> simp [h, hl]

/-- All earlier factors are evaluated on the *same* completed spatial word
and the same wave table. No independence between their tests is required. -/
def weight (a : ℝ) (L : List Segment) (E : Event I Ω) (b : I) (w : List I) (ω : Ω) :
    ℝ≥0∞ :=
  (L.map fun s => retain (ENNReal.ofReal (reserve a s)) (ω ∈ E s b w)).prod

@[simp] theorem weight_nil (a : ℝ) (E : Event I Ω) (b : I) (w : List I) (ω : Ω) :
    weight a [] E b w ω = 1 := rfl

theorem weight_cons :
    weight a (s :: L) E b w ω =
      retain (ENNReal.ofReal (reserve a s)) (ω ∈ E s b w) * weight a L E b w ω := by
  simp [weight]

theorem weight_take_succ (hi : i < L.length) :
    weight a (L.take (i + 1)) E b w ω =
      retain (ENNReal.ofReal (reserve a L[i])) (ω ∈ E L[i] b w) *
        weight a (L.take i) E b w ω := by
  rw [List.take_succ_eq_append_getElem hi, mul_comm]
  simp only [weight, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

theorem weight_bounds (hi : i < L.length) (ha : 0 ≤ a) (hs : L[i].u ≤ L[i].v) :
    ENNReal.ofReal (reserve a L[i]) * weight a (L.take i) E b w ω ≤
        weight a (L.take (i + 1)) E b w ω ∧
      weight a (L.take (i + 1)) E b w ω ≤ weight a (L.take i) E b w ω := by
  rw [weight_take_succ hi]
  obtain ⟨hl, hu⟩ := retain_bounds (ENNReal.ofReal_le_one.mpr (reserve_le_one ha hs))
    (ω ∈ E L[i] b w)
  exact ⟨mul_le_mul_left hl _, mul_le_of_le_one_left zero_le hu⟩

theorem weight_eq_one (h : ∀ s ∈ L, ω ∈ E s b w) : weight a L E b w ω = 1 := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [weight_cons, retain_of_mem (h s List.mem_cons_self), one_mul]
    exact ih fun t ht => h t (List.mem_cons_of_mem s ht)

theorem weight_congr {b' : I} {w' : List I} {ω' : Ω}
    (h : ∀ s ∈ L, ω ∈ E s b w ↔ ω' ∈ E s b' w') :
    weight a L E b w ω = weight a L E b' w' ω' := by
  unfold weight
  congr 1
  exact List.map_congr_left fun s hs => by rw [h s hs]

theorem measurable_retain [MeasurableSpace Ω] {S : Set Ω} (hS : MeasurableSet S) (l : ℝ≥0∞) :
    Measurable fun ω => retain l (ω ∈ S) := by
  classical
  exact Measurable.ite hS measurable_const measurable_const

theorem measurable_weight [MeasurableSpace Ω] (h : ∀ s ∈ L, MeasurableSet (E s b w)) :
    Measurable (weight a L E b w) := by
  induction L with
  | nil => exact measurable_const
  | cons s L ih =>
    simp only [show weight a (s :: L) E b w = fun ω =>
        retain (ENNReal.ofReal (reserve a s)) (ω ∈ E s b w) * weight a L E b w ω from
      funext fun _ => weight_cons]
    exact (measurable_retain (h s List.mem_cons_self) _).mul
      (ih fun t ht => h t (List.mem_cons_of_mem s ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
end

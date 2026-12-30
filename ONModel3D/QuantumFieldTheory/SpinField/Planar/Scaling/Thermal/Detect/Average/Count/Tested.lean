module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Mesh
import Mathlib.Tactic.Linarith

/-! The finite list of tests implies all local counts, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {i u v : ℕ} {x : ℝ}

/-- Width of the mesh of distances. -/
def fineness := tolerance t.α / 100

/-- Number of neighbors allowed in a pair test. -/
def degree := ⌊2 * N^(tolerance t.α / 4 + 3 * t.fineness)⌋₊

/-- The finitely many tests which are made with first exits. -/
structure Tested (ω : t.Ω U) (z : t.Stops U) : Prop where
  single : ∀ u ≤ t.f, ∀ x ∈ t.tests t.fineness, ∀ b : ↥(t.B U),
    ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α / 4) * (1 + t.crowd u x)
  apart : ∀ u ≤ t.f, ∀ v ≤ t.f, |t.height u - t.height v| ≤ separation t.α → ¬ t.Close ω z u v
  pair : ∀ u ≤ t.f, ∀ v ≤ t.f, ∀ j ≤ t.f, ∀ x ∈ t.tests t.fineness, x ≤ t.height j →
    ∀ b : ↥(t.B U), (∀ c, (t.nearby ω z u c x).card ≤ t.degree ∧
      (t.nearby ω z v c x).card ≤ t.degree) →
      ((t.pairs ω z u v b (t.height j) x).card : ℝ) ≤
        N^(tolerance t.α / 2) * (1 + t.crowd u (t.height j) * t.crowd v x)

theorem tolerance_pos : 0 < tolerance t.α := by
  have := margin_pos t.stop.pos
  unfold tolerance separation
  positivity

theorem fineness_pos : 0 < t.fineness := div_pos t.tolerance_pos (by norm_num)

private theorem one_shift {a b c : ℝ} (hb : 1 ≤ b) (h : a ≤ b*c) : 1 + a ≤ b * (1 + c) := by
  linarith only [hb,h]

theorem Tested.all {ω : t.Ω U} {z : t.Stops U} (h : t.Tested ω z) (hu : u ≤ t.f) (hi : i ≤ t.f)
    (b : ↥(t.B U)) (hx : x ∈ Set.Icc 0 (t.height i)) :
    ((t.nearby ω z u b x).card : ℝ) ≤
      N^(tolerance t.α / 4 + 3 * t.fineness) * (1 + t.crowd u x) := by
  obtain ⟨w,hw,hxw,-,hwx⟩ := t.test_exists t.fineness_pos hi hx
  have hn := t.size.base
  refine (Nat.cast_le.mpr (card_le_card (t.nearby_mono ω z u b hxw))).trans
    ((h.single u hu w hw b).trans ?_)
  rw [Real.rpow_add hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_shift (Real.one_le_rpow t.size.one
    (mul_nonneg (by norm_num) t.fineness_pos.le)) (t.crowd_shift u hwx)) (Real.rpow_nonneg hn.le _)

theorem Tested.pairs {ω : t.Ω U} {z : t.Stops U} (h : t.Tested ω z)
    (hN : 2 ≤ N^(tolerance t.α / 4)) (hu : u ≤ t.f) (hv : v ≤ t.f) (hi : i ≤ t.f)
    (b : ↥(t.B U)) (hx : x ∈ Set.Icc 0 (t.height i)) :
    ((t.pairs ω z u v b (t.height i) x).card : ℝ) ≤ N^(tolerance t.α) *
      (1 + t.crowd u x + t.crowd v x + t.crowd u (t.height i) * t.crowd v x) := by
  have hn := t.size.base
  have hn₁ := t.size.one
  have hτ := t.tolerance_pos
  let q := N^(tolerance t.α / 4 + 3 * t.fineness)
  have hq : 0 < q := Real.rpow_pos_of_pos hn _
  have hy : t.height i ∈ Set.Icc 0 (t.height i) := ⟨t.height_nonneg i,le_rfl⟩
  have hsq : 2 * (q * q) ≤ N^(tolerance t.α) := by
    calc
      _ ≤ N^(tolerance t.α / 4) * (q * q) := mul_le_mul_of_nonneg_right hN (mul_pos hq hq).le
      _ = N^(tolerance t.α / 4 + ((tolerance t.α / 4 + 3 * t.fineness) +
          (tolerance t.α / 4 + 3 * t.fineness))) := by
        rw [Real.rpow_add hn (tolerance t.α / 4),Real.rpow_add hn (_ + _)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by unfold fineness; linarith only [hτ])
  have hux := t.crowd_nonneg u x
  have hvx := t.crowd_nonneg v x
  have huy := t.crowd_nonneg u (t.height i)
  have hvy := t.crowd_nonneg v (t.height i)
  have hD := mul_nonneg huy hvx
  by_cases h₁ : 1 ≤ t.crowd u x
  · have h₂ := t.pairs_right ω z u v b (y := t.height i) fun c => h.all t hu hi c hx
    have h₃ := mul_le_mul_of_nonneg_right (h.all t hv hi b hy)
      (mul_nonneg hq.le (by linarith only [hux] : 0 ≤ 1 + t.crowd u x))
    have hswap := t.crowd_swap u v x (t.height i)
    calc
      _ ≤ q * (1 + t.crowd v (t.height i)) * (q * (1 + t.crowd u x)) := h₂.trans h₃
      _ ≤ q * (1 + t.crowd v (t.height i)) * (q * (2 * t.crowd u x)) := by
        gcongr
        linarith only [h₁]
      _ = 2 * (q*q) * (t.crowd u x + t.crowd v (t.height i) * t.crowd u x) := by ring
      _ ≤ N^(tolerance t.α) * (t.crowd u x + t.crowd v (t.height i) * t.crowd u x) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := by
        rw [hswap]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
        linarith only [hvx]
  by_cases h₂ : 1 ≤ t.crowd v x
  · have h₃ := t.pairs_left ω z u v b (y := t.height i) fun c => h.all t hv hi c hx
    have h₄ := mul_le_mul_of_nonneg_right (h.all t hu hi b hy)
      (mul_nonneg hq.le (by linarith only [hvx] : 0 ≤ 1 + t.crowd v x))
    calc
      _ ≤ q * (1 + t.crowd u (t.height i)) * (q * (1 + t.crowd v x)) := h₃.trans h₄
      _ ≤ q * (1 + t.crowd u (t.height i)) * (q * (2 * t.crowd v x)) := by
        gcongr
        linarith only [h₂]
      _ = 2 * (q*q) * (t.crowd v x + t.crowd u (t.height i) * t.crowd v x) := by ring
      _ ≤ N^(tolerance t.α) * (t.crowd v x + t.crowd u (t.height i) * t.crowd v x) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
        linarith only [hux]
  obtain ⟨w,hw,hxw,hwy,hwx⟩ := t.test_exists t.fineness_pos hi hx
  have he : 1 ≤ N^(3 * t.fineness) := Real.one_le_rpow hn₁
    (mul_nonneg (by norm_num) t.fineness_pos.le)
  have hdeg {l : ℕ} (hl : l ≤ t.f) (hc : ¬ 1 ≤ t.crowd l x) (c : ↥(t.B U)) :
      (t.nearby ω z l c w).card ≤ t.degree := by
    refine Nat.le_floor ((h.single l hl w hw c).trans ?_)
    rw [Real.rpow_add hn,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn.le _)
    refine (one_shift he (t.crowd_shift l hwx)).trans ?_
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (zero_le_one.trans he)
  have h₃ := h.pair u hu v hv i hi w hw hwy b fun c => ⟨hdeg hu h₁ c,hdeg hv h₂ c⟩
  refine (Nat.cast_le.mpr (card_le_card (t.pairs_mono ω z u v b hxw))).trans (h₃.trans ?_)
  have h₄ : 1 + t.crowd u (t.height i) * t.crowd v w ≤
      N^(3 * t.fineness) * (1 + t.crowd u (t.height i) * t.crowd v x) := by
    refine one_shift he ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (t.crowd_shift v hwx) huy
  calc
    _ ≤ N^(tolerance t.α / 2) *
        (N^(3 * t.fineness) * (1 + t.crowd u (t.height i) * t.crowd v x)) :=
      mul_le_mul_of_nonneg_left h₄ (Real.rpow_nonneg hn.le _)
    _ = N^(tolerance t.α / 2 + 3 * t.fineness) *
        (1 + t.crowd u (t.height i) * t.crowd v x) := by rw [Real.rpow_add hn,mul_assoc]
    _ ≤ N^(tolerance t.α) * (1 + t.crowd u (t.height i) * t.crowd v x) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn₁
        (by unfold fineness; linarith only [hτ])) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hux,hvx]) (Real.rpow_nonneg hn.le _)

/-- The tests imply the local counts before every level. -/
theorem Tested.sparse {ω : t.Ω U} {z : t.Stops U} (h : t.Tested ω z)
    (hN : 2 ≤ N^(tolerance t.α / 4)) (hi : i < t.f) : t.Sparse ω i z where
  single u hu b x hx := by
    refine (h.all t (hu.trans hi.le) hi b hx).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le t.size.one ?_) (by linarith only [t.crowd_nonneg u x]))
    unfold fineness
    linarith only [t.tolerance_pos]
  apart u hu v hv hd b hb c hc hne := by
    by_contra hn
    exact h.apart u (hu.trans hi.le) v (hv.trans hi.le) hd ⟨b,hb,c,hc,hne,not_le.mp hn⟩
  pair u hu v hv b x hx := h.pairs t hN (hu.trans hi.le) (hv.trans hi.le) hi b hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end

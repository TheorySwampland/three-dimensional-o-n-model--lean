module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Apart
import Mathlib.Tactic.Linarith

/-! Finitely many distances suffice for the local counts, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {u v j : ℕ} {x y η : ℝ}

/-- The distances to be tested: a fine mesh and the levels themselves. -/
def tests (η : ℝ) : Finset ℝ :=
  (range (⌈1/η⌉₊+1)).image (fun i : ℕ => i*η) ∪ (range (t.f+1)).image t.height

theorem tests_card (η : ℝ) : (t.tests η).card ≤ ⌈1/η⌉₊ + t.J + 2 := by
  have h₁ := card_union_le ((range (⌈1/η⌉₊+1)).image fun i : ℕ => (i:ℝ)*η)
    ((range (t.f+1)).image t.height)
  have h₂ := card_image_le (s := range (⌈1/η⌉₊+1)) (f := fun i : ℕ => (i:ℝ)*η)
  have h₃ := card_image_le (s := range (t.f+1)) (f := t.height)
  rw [card_range] at h₂ h₃
  have h₄ := t.stop.index
  unfold tests
  omega

theorem test_exists (hη : 0 < η) (hj : j ≤ t.f) (hx : x ∈ Set.Icc 0 (t.height j)) :
    ∃ w ∈ t.tests η, x ≤ w ∧ w ≤ t.height j ∧ w ≤ x + η := by
  have h₁ : x ≤ ⌈x/η⌉₊ * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have h₂ : (⌈x/η⌉₊:ℝ) * η ≤ x + η := by
    have h := (Nat.ceil_lt_add_one (div_nonneg hx.1 hη.le)).le
    calc
      _ ≤ (x/η + 1) * η := mul_le_mul_of_nonneg_right h hη.le
      _ = x + η := by field_simp
  rcases le_total ((⌈x/η⌉₊:ℝ) * η) (t.height j) with h | h
  · refine ⟨_,mem_union_left _ (mem_image.mpr ⟨⌈x/η⌉₊,mem_range.mpr ?_,rfl⟩),h₁,h,h₂⟩
    exact Nat.lt_succ_of_le (Nat.ceil_mono (div_le_div_of_nonneg_right
      (hx.2.trans (t.height_le hj)) hη.le))
  · exact ⟨_,mem_union_right _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩),hx.2,le_rfl,h.trans h₂⟩

theorem crowd_shift (u : ℕ) {w : ℝ} (h : w ≤ x + η) :
    t.crowd u w ≤ N^(3*η) * t.crowd u x := by
  unfold crowd
  rw [← mul_assoc,← Real.rpow_add t.size.base]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le t.size.one
    (by linarith only [h])) (t.survival_pos u).le

theorem nearby_mono (ω : t.Ω U) (z : t.Stops U) (u : ℕ) (b : ↥(t.B U)) (h : x ≤ y) :
    t.nearby ω z u b x ⊆ t.nearby ω z u b y := by
  intro a ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le t.size.one h) (Nat.cast_nonneg _))⟩

theorem pairs_mono (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) {w : ℝ} (h : x ≤ w) :
    t.pairs ω z u v b y x ⊆ t.pairs ω z u v b y w := by
  intro p hp
  obtain ⟨hp,hne,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hne,hd.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le t.size.one h) (Nat.cast_nonneg _))⟩

/-- Count the pairs by their second member. -/
theorem pairs_right (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) {A : ℝ}
    (h : ∀ c, ((t.nearby ω z u c x).card : ℝ) ≤ A) :
    ((t.pairs ω z u v b y x).card : ℝ) ≤ (t.nearby ω z v b y).card * A := by
  classical
  have hsub : t.pairs ω z u v b y x ⊆
      (t.nearby ω z v b y).biUnion fun c => (t.nearby ω z u c x).image fun a => (a,c) := by
    intro p hp
    obtain ⟨hp,-,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨p.2,h₂,mem_image.mpr ⟨p.1,mem_filter.mpr
      ⟨(mem_filter.mp h₁).1,hd⟩,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun c _ => (Nat.cast_le.mpr card_image_le).trans (h c)

/-- Count the pairs by their first member. -/
theorem pairs_left (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) {A : ℝ}
    (h : ∀ c, ((t.nearby ω z v c x).card : ℝ) ≤ A) :
    ((t.pairs ω z u v b y x).card : ℝ) ≤ (t.nearby ω z u b y).card * A := by
  classical
  have hsub : t.pairs ω z u v b y x ⊆
      (t.nearby ω z u b y).biUnion fun a => (t.nearby ω z v a x).image fun c => (a,c) := by
    intro p hp
    obtain ⟨hp,-,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨p.1,h₁,mem_image.mpr ⟨p.2,mem_filter.mpr
      ⟨(mem_filter.mp h₂).1,(dist_comm _ _).trans_le hd⟩,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun c _ => (Nat.cast_le.mpr card_image_le).trans (h c)

theorem crowd_swap (u v : ℕ) (x y : ℝ) :
    t.crowd v y * t.crowd u x = t.crowd u y * t.crowd v x := by
  unfold crowd
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local counts of previously stopped centers in a fixed stopping
level and distance class, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Past

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {ω : t.Ω U} {z : t.Stops U} {i u v l : ℕ} {b : ↥(t.B U)}

theorem crowd_nonneg (u : ℕ) (x : ℝ) : 0 ≤ t.crowd u x :=
  mul_nonneg (Real.rpow_nonneg t.resolution.pos.le _) (t.survival_pos u).le

theorem crowd_eq (u : ℕ) (x : ℝ) : t.crowd u x =
    N^(t.δ - 3 + 3*x + -Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u)) := by
  rw [Real.rpow_add t.resolution.pos]
  rfl

theorem past_mem {a : ↥(t.B U)} (ha : a ∈ t.past ω z i b) :
    a ∈ t.selected ω ∧ dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) ≤ t.r * N^(t.height (i+1)) ∧
      a ≠ b ∧ (z a).val < i := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp ha
  obtain ⟨h₄, h₅⟩ := mem_filter.mp h₁
  exact ⟨(mem_inter.mp h₄).1, h₅, h₂, h₃⟩

theorem past_nearby {a : ↥(t.B U)} (ha : a ∈ t.past ω z i b) :
    a ∈ t.nearby ω z (z a).val b (t.height (i+1)) := by
  obtain ⟨h₁, h₂, -, -⟩ := past_mem t ha
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨h₁, (t.mem_alive ..).mpr le_rfl⟩, h₂⟩

/-- An old center is separated in level from the current one. -/
theorem past_level (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z)
    (hf : step t.J ≤ tolerance t.α) {a : ↥(t.B U)} (ha : a ∈ t.past ω z i b) :
    t.height (z a).val + separation t.α ≤ t.height i := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := past_mem t ha
  obtain ⟨hh, -, -, hs⟩ := fine t hf
  have hp := separation_pos t
  have hm : t.height (z a).val ≤ t.height i :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₄.le) hh.le
  by_contra! hn
  have hd := hz.apart (z a).val h₄.le i le_rfl (by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith) a (mem_inter.mpr ⟨h₁, (t.mem_alive ..).mpr le_rfl⟩) b hb h₃
  rw [max_eq_right hm] at hd
  have hr : (0:ℝ) < t.r := Nat.cast_pos.mpr t.resolution.inner
  have hc := (mul_le_mul_iff_of_pos_left hr).mp (hd.trans h₂)
  have he := (Real.rpow_le_rpow_left_iff t.resolution.large).mp hc
  have hn : t.height (i+1) = t.height i + step t.J := by
    unfold height
    push_cast
    ring
  rw [hn] at he
  linarith

/-- Two centers of one distance class. -/
def Band (ω : t.Ω U) (i l : ℕ) (p : ↥(t.B U) × ↥(t.B U)) : Prop :=
  (l = 0 ∨ t.r * N^(t.height (l-1)) ≤ dist (Geometry.location t.r ω p.1) (Geometry.location t.r ω p.2)) ∧
    (l = i+1 ∨ dist (Geometry.location t.r ω p.1) (Geometry.location t.r ω p.2) ≤ t.r * N^(t.height l))

theorem band_exists (ω : t.Ω U) (i : ℕ) (p : ↥(t.B U) × ↥(t.B U)) :
    ∃ l ∈ range (i+2), Band t ω i l p := by
  classical
  by_cases h : ∃ l, dist (Geometry.location t.r ω p.1) (Geometry.location t.r ω p.2) ≤ t.r * N^(t.height l) ∧ l ≤ i
  · have hs := Nat.find_spec h
    refine ⟨Nat.find h, mem_range.mpr (by omega), ?_, .inr hs.1⟩
    rcases Nat.eq_zero_or_pos (Nat.find h) with h₀ | h₀
    · exact .inl h₀
    · right
      have hm := Nat.find_min h (Nat.sub_lt h₀ one_pos)
      by_contra! hn
      exact hm ⟨hn.le, by omega⟩
  · refine ⟨i+1, mem_range.mpr (by omega), .inr ?_, .inl rfl⟩
    by_contra! hn
    exact h ⟨i, by simpa only [Nat.add_sub_cancel] using hn.le, le_rfl⟩

/-- Pairs of old centers with prescribed levels and distance class. -/
def Cell (ω : t.Ω U) (z : t.Stops U) (i u v l : ℕ) (p : ↥(t.B U) × ↥(t.B U)) : Prop :=
  p.1 ≠ p.2 ∧ (z p.1).val = u ∧ (z p.2).val = v ∧ Band t ω i l p

open Classical in
theorem cell_count (hz : z ∈ t.good ω i) (hu : u ≤ i) (hv : v ≤ i) (hl : l ≤ i+1) :
    ((((t.past ω z i b) ×ˢ (t.past ω z i b)).filter (Cell t ω z i u v l)).card : ℝ) ≤
      N^(2 * tolerance t.α) * (1 + t.crowd u (t.height l) + t.crowd v (t.height l) +
        t.crowd u (t.height (i+1)) * t.crowd v (t.height l)) := by
  have hn := t.size.one
  have hh := t.resolution.width.le
  have hτ : 0 ≤ tolerance t.α := by
    have := separation_pos t
    unfold tolerance
    linarith
  have h₀ (j : ℕ) : 0 ≤ t.height j := mul_nonneg (Nat.cast_nonneg j) hh
  have hm (j : ℕ) (hj : j ≤ i+1) : t.height j ≤ t.height (i+1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh
  have c₁ := crowd_nonneg t u (t.height l)
  have c₂ := crowd_nonneg t v (t.height l)
  have c₃ := crowd_nonneg t u (t.height (i+1))
  have hs := mul_nonneg c₃ c₂
  have hd : N^(2 * tolerance t.α) = N^tolerance t.α * N^tolerance t.α := by
    rw [two_mul, Real.rpow_add t.resolution.pos]
  have hq : 1 ≤ N^tolerance t.α := Real.one_le_rpow hn hτ
  have hmem {p : ↥(t.B U) × ↥(t.B U)} (hp : p ∈ ((t.past ω z i b) ×ˢ (t.past ω z i b)).filter
      (Cell t ω z i u v l)) : p.1 ∈ t.nearby ω z u b (t.height (i+1)) ∧
        p.2 ∈ t.nearby ω z v b (t.height (i+1)) ∧ p.1 ≠ p.2 ∧ Band t ω i l p := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_filter.mp hp
    obtain ⟨h₆, h₇⟩ := mem_product.mp h₁
    refine ⟨?_, ?_, h₂, h₅⟩
    · rw [← h₃]
      exact past_nearby t h₆
    · rw [← h₄]
      exact past_nearby t h₇
  rcases Nat.lt_or_ge i l with h | h
  · have he : l = i+1 := by omega
    subst he
    have hc := card_le_card (t := t.nearby ω z u b (t.height (i+1)) ×ˢ
      t.nearby ω z v b (t.height (i+1))) fun p hp =>
        mem_product.mpr ⟨(hmem hp).1, (hmem hp).2.1⟩
    rw [card_product] at hc
    have h₁ := hz.single u hu b _ ⟨h₀ (i+1), le_rfl⟩
    have h₂ := hz.single v hv b _ ⟨h₀ (i+1), le_rfl⟩
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul]
    refine (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hd]
    ring
  · have hc := card_le_card (t := t.pairs ω z u v b (t.height (i+1)) (t.height l)) fun p hp => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hmem hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩, h₃, h₄.2.resolve_left (by omega)⟩
    refine (Nat.cast_le.mpr hc).trans ((hz.pair u hu v hv b _ ⟨h₀ l, hm l hl⟩).trans ?_)
    rw [hd]
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hq) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
import Mathlib.Tactic.Linarith

/-! Different surviving centers of nearly the same level are far apart,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {u v : ℕ} {c : Site}

theorem height_nonneg (u : ℕ) : 0 ≤ t.height u := mul_nonneg (Nat.cast_nonneg u) t.stop.width.le

theorem height_mono (h : u ≤ v) : t.height u ≤ t.height v :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) t.stop.width.le

theorem height_le (h : u ≤ t.f) : t.height u ≤ 1 := (t.height_mono h).trans t.stop.unit

private theorem exponent_of_le (hs : step t.J ≤ tolerance t.α) (hu : u ≤ t.f)
    (hvu : t.height v ≤ t.height u) (hd : t.height u - t.height v ≤ separation t.α) :
    2 * t.δ - 3 + 3 * (t.height u + separation t.α) -
      Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) - Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v) ≤
      -(margin t.α / 2) := by
  have h₁ := (t.stop.margin_bound (t.height_nonneg u) (t.height_mono hu)).2.2
  have h₂ := t.stop.k_upper (t.height_nonneg v) hvu (t.height_le hu)
  have ha := t.stop.pos
  have hm := margin_pos ha
  have h₃ : slack t.α (step t.J) ≤ margin t.α / 1000 := by
    have h₄ := mul_le_mul t.stop.small hs t.stop.width.le (by norm_num : (0:ℝ) ≤ 1/8)
    unfold tolerance separation at h₄
    unfold slack
    linarith only [h₄,hm]
  change 2 * t.δ - 3 + 3 * t.height u - 2 * _ < _ at h₁
  unfold separation at hd ⊢
  linarith only [h₁,h₂,h₃,hd,hm]

theorem close_exponent (hs : step t.J ≤ tolerance t.α) (hu : u ≤ t.f) (hv : v ≤ t.f)
    (hd : |t.height u - t.height v| ≤ separation t.α) :
    2 * t.δ - 3 + 3 * (max (t.height u) (t.height v) + separation t.α) -
      Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) - Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v) ≤
      -(margin t.α / 2) := by
  rcases le_total (t.height v) (t.height u) with h | h
  · rw [max_eq_left h]
    exact t.exponent_of_le hs hu h ((le_abs_self _).trans hd)
  · rw [max_eq_right h]
    have h₁ := t.exponent_of_le hs hv h ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hd))
    linarith only [h₁]

/-- Two different surviving centers are closer than the prescribed distance. -/
def Close (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) : Prop :=
  ∃ a ∈ t.selected ω ∩ t.alive u z, ∃ b ∈ t.selected ω ∩ t.alive v z, a ≠ b ∧
    dist (Geometry.location t.r ω a) (Geometry.location t.r ω b) <
      t.r * N^(max (t.height u) (t.height v) + separation t.α)

theorem close_tail (ω : t.Ω U) (hU : U ⊆ move c (box (2*R))) (hs : step t.J ≤ tolerance t.α)
    (hu : u ≤ t.f) (hv : v ≤ t.f) (hd : |t.height u - t.height v| ≤ separation t.α) :
    (t.exits U).real {z | t.Close ω z u v} ≤ 42875 * N^(-(margin t.α / 2)) := by
  classical
  have hn := t.size.base
  let x := max (t.height u) (t.height v) + separation t.α
  let T (a : ↥(t.B U)) := (t.around ω a x).filter fun b => a ≠ b
  let F (a b : ↥(t.B U)) : Set (t.Stops U) := {z | a ∈ t.alive u z ∧ b ∈ t.alive v z}
  have hsub : {z | t.Close ω z u v} ⊆ ⋃ a ∈ t.selected ω, ⋃ b ∈ T a, F a b := by
    rintro z ⟨a,ha,b,hb,hne,hab⟩
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hb,(dist_comm _ _).trans_le hab.le⟩,hne⟩,ha',hb'⟩⟩
  have hp := (mul_pos (t.survival_pos u) (t.survival_pos v)).le
  have hx := Real.rpow_nonneg hn.le (t.δ-3+3*x)
  have hin (a) (ha : a ∈ t.selected ω) : (t.exits U).real (⋃ b ∈ T a, F a b) ≤
      125 * N^(t.δ-3+3*x) * (t.survival u * t.survival v) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b hb =>
      (t.pair_probability hu hv (mem_filter.mp hb).2).le).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp
    change ((T a).card : ℝ) ≤ _
    rcases (T a).eq_empty_or_nonempty with h | ⟨b,hb⟩
    · rw [h,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hb,hne⟩ := mem_filter.mp hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (t.around_large ω a (t.side_le ω hb ha hne.symm hd))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((sum_le_card_nsmul _ _ _ hin).trans ?_))
  have hc : ((t.selected ω).card : ℝ) ≤ 343 * N^t.δ := by
    refine le_trans (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_coe _))) ?_
    exact t.size.candidates hU
  rw [nsmul_eq_mul]
  calc
    _ ≤ 343 * N^t.δ * (125 * N^(t.δ-3+3*x) * (t.survival u * t.survival v)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (by norm_num) hx) hp)
    _ = 42875 * N^(2 * t.δ - 3 + 3 * x - Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) -
        Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v)) := by
      have he : 2 * t.δ - 3 + 3 * x - Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) -
          Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v) = t.δ + (t.δ-3+3*x) +
          (-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) +
            -Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v)) := by ring
      have hs : N^(-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height u) +
          -Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height v)) = t.survival u * t.survival v :=
        Real.rpow_add hn _ _
      rw [he,Real.rpow_add hn (t.δ + (t.δ-3+3*x)),Real.rpow_add hn t.δ,hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.size.one
      (t.close_exponent hs hu hv hd)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end

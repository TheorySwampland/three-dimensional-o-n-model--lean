module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the costs over all old centers, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Past

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics NonGaussian Qualification
open NonGaussian.Threshold (axial)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}
    {ω : t.Ω U} {z : t.Stops U} {i u v l : ℕ} {b : ↥(t.B U)}

/-- The common exponent of a class. -/
def rank (u v l : ℕ) : ℝ := max (t.height (l-1)) (max (t.height u) (t.height v) + t.σ)

theorem rank_radius {a c : ↥(t.B U)} (hb : Band t ω i l (a, c)) :
    Scale.radius t.r N (rank t (z a).val (z c).val l) ≤ t.reach ω z a c := by
  have hs : 0 < t.σ := t.resolution.reserve
  have hq : Scale.radius t.r N (max (t.height (z a).val) (t.height (z c).val) + t.σ) ≤
      max (t.length (z a).val) (t.length (z c).val) := by
    rcases le_total (t.height (z a).val) (t.height (z c).val) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  unfold rank
  rcases le_total (t.height (l-1)) (max (t.height (z a).val) (t.height (z c).val) + t.σ) with h | h
  · rw [max_eq_right h]
    exact hq.trans (le_max_left _ _)
  · rw [max_eq_left h]
    rcases hb.1 with h₀ | h₀
    · have h₁ := (height_nonneg t (z a).val).trans (le_max_left _ (t.height (z c).val))
      rw [h₀, Nat.zero_sub, show t.height 0 = 0 by simp [height]] at h
      linarith
    · exact (Nat.floor_mono h₀).trans (le_max_right _ _)

/-- One pair of old windows. -/
theorem reach_cost {a c : ↥(t.B U)} (hb : Band t ω i l (a, c)) :
    (t.strength (z a).val * t.strength (z c).val * Threshold.axial ν (t.reach ω z a c))^2 ≤
      t.C^2 * N^((Q ν t.r N (t.height (z a).val + t.σ) -
        Q ν t.r N (rank t (z a).val (z c).val l)) +
          (Q ν t.r N (t.height (z c).val + t.σ) - Q ν t.r N (rank t (z a).val (z c).val l))) := by
  let y := rank t (z a).val (z c).val l
  have hp (n : ℕ) := Row.axial_pos t.resolution.growth.free n
  have hd := axial_drop t (rank_radius t (z := z) hb)
  have h₁ := strength_sq t (z a).val
  have h₂ := strength_sq t (z c).val
  have h₃ := pow_le_pow_left₀ (hp _).le hd 2
  rw [mul_pow, mul_pow, Real.rpow_add t.resolution.pos,
    Scale.Q_power t.resolution.growth.free t.resolution.large,
    Scale.Q_power t.resolution.growth.free t.resolution.large]
  refine (mul_le_mul (mul_le_mul h₁ h₂ (sq_nonneg _) (one_div_pos.mpr (hp _)).le) h₃
    (sq_nonneg _) (by have := hp (Scale.radius t.r N (t.height (z a).val + t.σ))
                      have := hp (Scale.radius t.r N (t.height (z c).val + t.σ))
                      positivity)).trans (le_of_eq ?_)
  change _ * _ * (t.C * Threshold.axial ν (Scale.radius t.r N y))^2 =
    t.C^2 * (Threshold.axial ν (Scale.radius t.r N y) / _ * (Threshold.axial ν (Scale.radius t.r N y) / _))
  ring

theorem rank_gap (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z)
    (hf : step t.J ≤ tolerance t.α) {a c : ↥(t.B U)} (ha : a ∈ t.past ω z i b)
    (hc : c ∈ t.past ω z i b) (hne : a ≠ c) (hq : Band t ω i l (a, c)) :
    t.height l - step t.J ≤ rank t (z a).val (z c).val l ∧
      (separation t.α ≤ rank t (z a).val (z c).val l - t.height (z a).val + 3 * step t.J ∨
        separation t.α ≤ rank t (z a).val (z c).val l - t.height (z c).val + 3 * step t.J) := by
  obtain ⟨hh, hs, -, -⟩ := fine t hf
  have hr₁ : t.height (l-1) ≤ rank t (z a).val (z c).val l := le_max_left _ _
  have hr₂ : max (t.height (z a).val) (t.height (z c).val) + t.σ ≤
      rank t (z a).val (z c).val l := le_max_right _ _
  have m₁ := le_max_left (t.height (z a).val) (t.height (z c).val)
  have m₂ := le_max_right (t.height (z a).val) (t.height (z c).val)
  have hl : t.height l - step t.J ≤ t.height (l-1) := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      simp only [Nat.zero_sub]
      linarith
    · have h₁ := height_succ t (l-1)
      rw [Nat.sub_add_cancel h] at h₁
      linarith
  refine ⟨hl.trans hr₁, ?_⟩
  by_cases hd : |t.height (z a).val - t.height (z c).val| ≤ separation t.α
  · left
    rcases hq.2 with h | h
    · have h₁ := past_level t hz hb hf ha
      subst h
      rw [Nat.add_sub_cancel] at hr₁
      linarith
    · obtain ⟨a₁, -, -, a₄⟩ := past_mem t ha
      obtain ⟨c₁, -, -, c₄⟩ := past_mem t hc
      have hp := hz.apart _ a₄.le _ c₄.le hd a (mem_inter.mpr ⟨a₁, (t.mem_alive ..).mpr le_rfl⟩)
        c (mem_inter.mpr ⟨c₁, (t.mem_alive ..).mpr le_rfl⟩) hne
      have hr : (0:ℝ) < t.r := Nat.cast_pos.mpr t.resolution.inner
      have he := (Real.rpow_le_rpow_left_iff t.resolution.large).mp
        ((mul_le_mul_iff_of_pos_left hr).mp (hp.trans h))
      linarith
  · push Not at hd
    rcases abs_cases (t.height (z a).val - t.height (z c).val) with ⟨h, -⟩ | ⟨h, -⟩
    · right
      linarith
    · left
      linarith

open Classical in
theorem cell_sum (hz : z ∈ t.good ω i) (hb : b ∈ t.selected ω ∩ t.alive i z) (hi : i < t.f)
    (hf : step t.J ≤ tolerance t.α) (hl : l ≤ i+1) :
    ∑ p ∈ ((t.past ω z i b) ×ˢ (t.past ω z i b)).filter (Cell t ω z i u v l),
      (t.strength (z p.1).val * t.strength (z p.2).val * Threshold.axial ν (t.reach ω z p.1 p.2))^2 ≤
        4 * t.C^2 * N^(-(separation t.α / 2)) := by
  let S := ((t.past ω z i b) ×ˢ (t.past ω z i b)).filter (Cell t ω z i u v l)
  have hN := t.resolution.pos
  rcases S.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · change ∑ p ∈ S, _ ≤ _
    rw [he, sum_empty]
    positivity
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_filter.mp hp
  obtain ⟨h₆, h₇⟩ := mem_product.mp h₁
  obtain ⟨g₁, g₂⟩ := rank_gap t hz hb hf h₆ h₇ h₂ h₅
  rw [h₃, h₄] at g₁ g₂
  have hu : u < i := h₃ ▸ (past_mem t h₆).2.2.2
  have hv : v < i := h₄ ▸ (past_mem t h₇).2.2.2
  have hy : rank t u v l ≤ 1 := by
    have hold : max (t.height u) (t.height v) ≤ t.height i :=
      max_le (height_mono t hu.le) (height_mono t hv.le)
    have hs : t.σ ≤ step t.J := (fine t hf).2.2.1
    refine max_le (t.height_le_one (by omega)) ?_
    exact (add_le_add hold hs).trans ((height_succ t i).symm.trans_le (t.height_le_one hi))
  have hc := pair_cost t hf hi (y := rank t u v l) hy
    ((add_le_add_left (le_max_left _ _) _).trans (le_max_right _ _))
    ((add_le_add_left (le_max_right _ _) _).trans (le_max_right _ _)) hl g₁ g₂
  have hn := cell_count t (b := b) hz hu.le hv.le hl
  let E := (Q ν t.r N (t.height u + t.σ) - Q ν t.r N (rank t u v l)) +
    (Q ν t.r N (t.height v + t.σ) - Q ν t.r N (rank t u v l))
  have hE : 0 < N^E := Real.rpow_pos_of_pos hN _
  have hs : ∑ p ∈ S, (t.strength (z p.1).val * t.strength (z p.2).val *
      Threshold.axial ν (t.reach ω z p.1 p.2))^2 ≤ S.card • (t.C^2 * N^E) :=
    sum_le_card_nsmul _ _ _ fun q hq => by
      obtain ⟨-, -, q₃, q₄, q₅⟩ := mem_filter.mp hq
      have h := reach_cost t (z := z) q₅
      rw [q₃, q₄] at h ⊢
      exact h
  refine hs.trans ?_
  rw [nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right hn hE.le
  have hw := mul_le_mul_of_nonneg_left (hm.trans hc) (sq_nonneg t.C)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Past
end

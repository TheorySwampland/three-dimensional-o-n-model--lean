module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Collision.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay for a collision immediately at the level where it is detected.
The separate terminal event needs only the one-center survival law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    {c : Site} (ω : t.Ω U) {i : ℕ}

def collision (i : ℕ) : Set (t.Stops U) :=
  {z | ∃ a ∈ t.active ω i z, ∃ b ∈ t.collisionPeers ω i a, b ∈ t.alive i z}

private theorem crowd_exponent (hi : i < t.f) :
    2*t.δ - 3 + 3*t.height (i+1) -
      2*Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i) ≤ -epsilon t.α := by
  have hm := (t.stop.margin_bound (t.height_nonneg i) (t.height_mono hi.le)).2.2
  change 2*t.δ - 3 + 3*t.height i -
    2*Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i) < -margin t.α at hm
  have hf := t.resolution.fine
  rw [t.height_succ]
  unfold margin at hm
  unfold epsilon at hf ⊢
  linarith only [hm, hf, sq_nonneg t.α]

private theorem selected_card (hU : U ⊆ move c (box (2*R))) :
    ((t.selected ω).card:ℝ) ≤ 343*N^t.δ :=
  (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_coe _))).trans (t.size.candidates hU)

theorem collision_bound (hU : U ⊆ move c (box (2*R))) (hi : i < t.f) :
    (t.exits U).real (t.collision ω i) ≤ 117649 * N^(-epsilon t.α) := by
  let F (a b : ↥(t.B U)) : Set (t.Stops U) := {z | a ∈ t.alive i z ∧ b ∈ t.alive i z}
  have hsub : t.collision ω i ⊆ ⋃ a ∈ t.selected ω, ⋃ b ∈ t.collisionPeers ω i a, F a b := by
    rintro z ⟨a,ha,b,hb,hz⟩
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,ha',hz⟩⟩
  have hinner (a : ↥(t.B U)) (ha : a ∈ t.selected ω) :
      (t.exits U).real (⋃ b ∈ t.collisionPeers ω i a, F a b) ≤
        343 * N^(t.δ-3+3*t.height (i+1)) * (t.survival i * t.survival i) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((sum_le_card_nsmul _ _ _ fun b hb =>
        (t.pair_probability hi.le hi.le (mem_filter.mp hb).2.1.symm).le).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (t.collisionPeers_card ω i ha)
      (mul_nonneg (t.survival_pos i).le (t.survival_pos i).le)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ _ hinner).trans ?_))
  rw [nsmul_eq_mul]
  calc
    _ ≤ 343*N^t.δ * (343 * N^(t.δ-3+3*t.height (i+1)) * (t.survival i * t.survival i)) :=
      mul_le_mul_of_nonneg_right (t.selected_card ω hU) (by
        have := t.size.base
        have := t.survival_pos i
        positivity)
    _ = 117649 * N^(2*t.δ - 3 + 3*t.height (i+1) -
        2*Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)) := by
      rw [show t.survival i = N^(-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)) from rfl]
      rw [show 2*t.δ - 3 + 3*t.height (i+1) -
          2*Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i) =
          t.δ + (t.δ-3+3*t.height (i+1)) +
            (-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i) +
             -Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)) by ring]
      rw [Real.rpow_add t.size.base (t.δ + (t.δ-3+3*t.height (i+1)))
          (-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i) +
           -Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)),
        Real.rpow_add t.size.base t.δ (t.δ-3+3*t.height (i+1)),
        Real.rpow_add t.size.base (-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i))
          (-Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le t.size.one (t.crowd_exponent hi)) (by norm_num)

theorem unsafe_bound (hU : U ⊆ move c (box (2*R))) (hi : i < t.f) :
    (t.exits U).real (t.safe ω i)ᶜ ≤ 117649 * (t.J:ℝ) * N^(-epsilon t.α) := by
  classical
  have hsub : (t.safe ω i)ᶜ ⊆ ⋃ j ∈ range (i+1), t.collision ω j := by
    intro z hz
    by_contra ho
    apply hz
    intro j hj a ha b hb hne he
    exact ho (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr (by omega),a,ha,b,
      mem_filter.mpr ⟨(mem_inter.mp hb).1,hne.symm,he.symm⟩,(mem_inter.mp hb).2⟩)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_card_nsmul _ _ _ fun j hj => t.collision_bound ω hU (by
        have := mem_range.mp hj
        omega)).trans ?_))
  rw [nsmul_eq_mul, card_range]
  have ht : ((i+1:ℕ):ℝ) ≤ t.J := Nat.cast_le.mpr ((Nat.succ_le_iff.mpr hi).trans t.stop.index)
  calc
    _ = 117649 * ((i+1:ℕ):ℝ) * N^(-epsilon t.α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
      (Real.rpow_nonneg t.size.base.le _)

theorem terminal_bound (hU : U ⊆ move c (box (2*R))) :
    (t.exits U).real {z | (t.active ω t.f z).Nonempty} ≤ 343 * N^(-epsilon t.α) := by
  have hsub : {z | (t.active ω t.f z).Nonempty} ⊆
      ⋃ b ∈ t.selected ω, {z | b ∈ t.alive t.f z} := by
    rintro z ⟨b,hb⟩
    exact Set.mem_iUnion₂.mpr ⟨b,(mem_inter.mp hb).1,(mem_inter.mp hb).2⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((sum_le_card_nsmul _ _ _ fun b _ => (t.alive_probability (le_refl t.f) b).le).trans ?_))
  rw [nsmul_eq_mul]
  exact ((mul_le_mul_of_nonneg_right (t.selected_card ω hU) (t.survival_pos _).le).trans_eq
    (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left (t.stop.terminal t.size.one) (by norm_num))

omit ω in
theorem unsafe_average (hU : U ⊆ move c (box (2*R))) (hi : i < t.f) :
    (∫ ω, (t.exits U).real (t.safe ω i)ᶜ ∂(t.law U).toMeasure) ≤
      117649 * (t.J:ℝ) * N^(-epsilon t.α) := by
  exact (integral_mono Integrable.of_finite (integrable_const _) fun ω =>
    t.unsafe_bound ω hU hi).trans_eq (by simp)

omit ω in
theorem terminal_average (hU : U ⊆ move c (box (2*R))) :
    (∫ ω, (t.exits U).real {z | (t.active ω t.f z).Nonempty} ∂(t.law U).toMeasure) ≤
      343 * N^(-epsilon t.α) := by
  exact (integral_mono Integrable.of_finite (integrable_const _) fun ω =>
    t.terminal_bound ω hU).trans_eq (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end

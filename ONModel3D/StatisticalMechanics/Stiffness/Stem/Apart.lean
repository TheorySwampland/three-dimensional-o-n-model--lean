module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Near
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! If the mean free distance grew linearly in a phase, then all free distances
between two small boxes far apart on an axis would grow linearly, outside an
event of small probability, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β l : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem box_mono {r R : ℕ} (h : r ≤ R) : box r ⊆ box R := fun x hx => by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  exact fun i => ⟨by have := (hx i).1; omega, by have := (hx i).2; omega⟩

/-- The event that two boxes at distance L have a short free distance. -/
def close (β l : ℝ) (p : SpinSpace N) (k : Fin 3) (ρ : ℝ) (L : ℕ) : Set (SpinConfiguration N) :=
  {σ | ∃ x ∈ box ⌊ρ * L⌋₊, ∃ y ∈ box ⌊ρ * L⌋₊,
    distance β (amplitude p σ) x (Pi.single k (L : ℤ) + y) ≤ l * L / 4}

theorem measurableSet_close (β l : ℝ) (p : SpinSpace N) (k : Fin 3) (ρ : ℝ) (L : ℕ) :
    MeasurableSet (close β l p k ρ L) := by
  have he : close β l p k ρ L = ⋃ x ∈ box ⌊ρ * L⌋₊, ⋃ y ∈ box ⌊ρ * L⌋₊,
      {σ | distance β (amplitude p σ) x (Pi.single k (L : ℤ) + y) ≤ l * L / 4} := by
    ext σ
    simp only [close, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [he]
  exact Finset.measurableSet_biUnion _ fun x _ => Finset.measurableSet_biUnion _ fun y _ =>
    measurableSet_le (measurable_distance β p _ _) measurable_const

theorem exists_apart (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1) (k : Fin 3)
    (hl : 0 < l) (h1 : ∀ n : ℕ, l * n ≤ mileage β ν p k n)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ mileage β ν p k m ≤ (l + ε) * m) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ∀ η : ℝ, 0 < η → ∃ᶠ L : ℕ in atTop,
      ν.toMeasure.real (close β l p k ρ L) ≤ η := by
  obtain ⟨ρ, hρ, hnear⟩ := exists_near (N := N) hN hβ (θ := l / 16) (by positivity)
  refine ⟨min ρ (1/4), lt_min hρ (by norm_num), min_le_right _ _, fun η hη => ?_⟩
  obtain ⟨m, hm, hlong⟩ := exists_long hN hβ hν hp k hl h1 h2 (show 0 < η / 3 by positivity)
  have ht : Tendsto (fun n : ℕ => n * m) atTop atTop := tendsto_id.atTop_mul_const' (by omega)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [hlong, ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).eventually
    (hnear (η / 3) (by positivity)), eventually_gt_atTop 0] with n h3 h4 hn
  let L := n * m
  have hL : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have h5 := h4 ν hν.gibbs p hp 0
  have h6 := h4 ν hν.gibbs p hp (Pi.single k (L : ℤ))
  let B (z : Site) : Set (SpinConfiguration N) := {σ | ∃ x ∈ box ⌊ρ * (L:ℝ)⌋₊,
    l / 16 * (L:ℝ) < distance β (amplitude p σ) z (z + x)}
  let A : Set (SpinConfiguration N) :=
    {σ | distance β (amplitude p σ) 0 (Pi.single k (L : ℤ)) ≤ l * (n * m) / 2}
  have hsub : ∀ᵐ σ ∂ν.toMeasure, σ ∈ close β l p k (min ρ (1/4)) L →
      σ ∈ A ∪ (B 0 ∪ B (Pi.single k (L : ℤ))) := by
    filter_upwards [ae_inner hβ.le hν.gibbs hp] with σ hσ hc
    obtain ⟨x, hx, y, hy, hd⟩ := hc
    have hr : ⌊min ρ (1/4) * (L:ℝ)⌋₊ ≤ ⌊ρ * (L:ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le)
    by_contra hcon
    simp only [Set.mem_union, not_or, A, B, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      not_le] at hcon
    have h7 := hcon.2.1 x (box_mono hr hx)
    have h8 := hcon.2.2 y (box_mono hr hy)
    rw [zero_add] at h7
    rw [distance_comm] at h8
    have h9 := distance_triangle hβ hσ 0 x (Pi.single k (L : ℤ))
    have h10 := distance_triangle hβ hσ x (Pi.single k (L : ℤ) + y) (Pi.single k (L : ℤ))
    have h11 := hcon.1
    have h12 : (L:ℝ) = n * m := by simp only [L]; push_cast; rfl
    rw [← h12] at h11
    have h13 := mul_pos hl hL
    linarith only [h7, h8, h9, h10, h11, hd, h13]
  calc _ ≤ ν.toMeasure.real (A ∪ (B 0 ∪ B (Pi.single k (L : ℤ)))) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ η / 3 + (η / 3 + η / 3) := (measureReal_union_le _ _).trans
        (add_le_add h3 ((measureReal_union_le _ _).trans (add_le_add h5 h6)))
    _ = η := by ring

/-- Outside the event the free two-point function is exponentially small. -/
theorem free_le_of_not_close (hβ : 0 < β) {k : Fin 3} {ρ : ℝ} {L : ℕ} {σ : SpinConfiguration N}
    (hσ : IsInner (amplitude p σ)) (h : σ ∉ close β l p k ρ L) {x y : Site}
    (hx : x ∈ box ⌊ρ * L⌋₊) (hy : y ∈ box ⌊ρ * L⌋₊) :
    free β (amplitude p σ) x (Pi.single k (L : ℤ) + y) ≤ Real.exp (-(l * L / 4)) := by
  have h1 : l * L / 4 < distance β (amplitude p σ) x (Pi.single k (L : ℤ) + y) := by
    by_contra hn
    exact h ⟨x, hx, y, hy, not_lt.mp hn⟩
  have h2 := free_pos hβ hσ x (Pi.single k (L : ℤ) + y)
  rw [← Real.log_le_iff_le_exp h2]
  unfold distance at h1
  linarith only [h1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end

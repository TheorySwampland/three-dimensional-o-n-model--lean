module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.State

/-! The weight of a path through cells which do not touch, and the weights of the marks in units
of the tubes, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space)
open Tube (gap dist share)
open scoped Classical ENNReal

variable {V ι : Type} {g : ℕ} {x x' : Cell} {F F' : Space → ℝ≥0∞}

theorem exists_gap (x y : Cell) : ∃ k, (y k - x k).natAbs = gap x y := by
  rw [gap]
  rcases max_cases (y 0 - x 0).natAbs (max (y 1 - x 1).natAbs (y 2 - x 2).natAbs) with h | h
  · exact ⟨0, h.1.symm⟩
  · rcases max_cases (y 1 - x 1).natAbs (y 2 - x 2).natAbs with h' | h'
    · exact ⟨1, (h.1.trans h'.1).symm⟩
    · exact ⟨2, (h.1.trans h'.1).symm⟩

/-- The distance of points in cells which do not touch. -/
theorem room_dist (h : 2 ≤ gap x x') {y u : Space} (hy : y ∈ room g x) (hu : u ∈ room g x') :
    ‖y - u‖⁻¹ ≤ 2 * near g x x' := by
  have hs := side_pos g
  obtain ⟨k, hk⟩ := exists_gap x x'
  have h1 : side g * x k ≤ y k ∧ y k ≤ side g * x k + side g := hy k
  have h2 : side g * x' k ≤ u k ∧ u k ≤ side g * x' k + side g := hu k
  have h3 : ((gap x x' : ℕ) : ℝ) = |(x' k : ℝ) - x k| := by
    rw [← hk, Nat.cast_natAbs]; push_cast; rfl
  have h4 : (2 : ℝ) ≤ gap x x' := by exact_mod_cast h
  have h5 : side g * (gap x x' : ℝ) / 2 ≤ ‖y - u‖ := by
    refine le_trans ?_ (Mass.coord_le (y - u) k)
    rw [PiLp.sub_apply]
    have h6 : side g * (gap x x' : ℝ) - side g ≤ |y k - u k| := by
      rw [h3]
      rcases abs_cases ((x' k : ℝ) - x k) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> rw [h7]
      · exact le_abs.mpr (.inr (by linarith))
      · exact le_abs.mpr (.inl (by linarith))
    nlinarith
  have h6 : 0 < side g * (gap x x' : ℝ) / 2 := by positivity
  refine (inv_anti₀ h6 h5).trans_eq ?_
  rw [near, inv_div]
  ring

/-- The product of the edges of a path of cells. -/
def haul (g : ℕ) : Cell → List Cell → ℝ
  | _, [] => 1
  | x, x' :: l => near g x x' * haul g x' l

theorem haul_nonneg (g : ℕ) (x : Cell) (l : List Cell) : 0 ≤ haul g x l := by
  induction l generalizing x with
  | nil => exact zero_le_one
  | cons x' l ih => exact mul_nonneg (near_nonneg _ _ _) (ih x')

theorem haul_travel (g : ℕ) (z : V → Cell) (v : V) (l : List V) :
    haul g (z v) (l.map z) = travel (dist (side g) z) (v :: l) := by
  induction l generalizing v with
  | nil => rfl
  | cons v' l ih => rw [List.map_cons, haul, ih, travel]; rfl

theorem relay_le {M : ℝ} (hM : 0 ≤ M) (hF : ∀ u, F u ≤ ENNReal.ofReal M) (l : List Cell) (x : Cell)
    (h : (x :: l).IsChain fun a b => 2 ≤ gap a b) {y : Space} (hy : y ∈ room g x) :
    relay g F l y ≤ ENNReal.ofReal ((2 * side g ^ 3) ^ l.length * haul g x l * M) := by
  have hs := side_pos g
  induction l generalizing x y with
  | nil => simpa [relay, haul] using hF y
  | cons x' l ih =>
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp h
    set A := (2 * side g ^ 3) ^ l.length * haul g x' l * M with hA
    have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (haul_nonneg _ _ _)) hM
    have h3 (u : Space) : ENNReal.ofReal (bump g x' u) * (ENNReal.ofReal (‖y - u‖⁻¹) * relay g F l u) ≤
        (room g x').indicator (fun _ => ENNReal.ofReal (2 * near g x x' * A)) u := by
      by_cases hu : u ∈ room g x'
      · rw [Set.indicator_of_mem hu, ENNReal.ofReal_mul (mul_nonneg zero_le_two (near_nonneg _ _ _))]
        have h4 : ENNReal.ofReal (bump g x' u) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (bump_le_one g x' u)
        exact (mul_le_of_le_one_left' h4).trans (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (room_dist h1 hy hu)) (ih x' h2 hu))
      · have : bump g x' u = 0 := by
          by_contra hn
          exact hu (bump_room hn)
        rw [this, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_indicator (measurableSet_room _ _), setLIntegral_const, volume_room,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two (near_nonneg _ _ _)) hA0), haul,
      List.length_cons]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hA]
    ring

/-- The weight of a path. -/
theorem passage_le {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hF : ∀ u, F u ≤ ENNReal.ofReal M)
    (hF' : ∀ u, F' u ≤ ENNReal.ofReal M') (x : Cell) (l : List Cell)
    (h : (x :: l).IsChain fun a b => 2 ≤ gap a b) : passage g F F' (x :: l) ≤
      ENNReal.ofReal ((2 * side g ^ 3) ^ (l.length + 1) * haul g x l * (M * M')) := by
  have hs := side_pos g
  set A := (2 * side g ^ 3) ^ l.length * haul g x l * M' with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (haul_nonneg _ _ _)) hM'
  have h3 (u : Space) : ENNReal.ofReal (bump g x u) * (F u * relay g F' l u) ≤
      (room g x).indicator (fun _ => ENNReal.ofReal (M * A)) u := by
    by_cases hu : u ∈ room g x
    · rw [Set.indicator_of_mem hu, ENNReal.ofReal_mul hM]
      have h4 : ENNReal.ofReal (bump g x u) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (bump_le_one g x u)
      exact (mul_le_of_le_one_left' h4).trans (mul_le_mul' (hF u) (relay_le hM' hF' l x h hu))
    · have : bump g x u = 0 := by
        by_contra hn
        exact hu (bump_room hn)
      rw [this, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_indicator (measurableSet_room _ _), setLIntegral_const, volume_room,
    ← ENNReal.ofReal_mul (mul_nonneg hM hA0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 0 ≤ haul g x l * (M * M') := mul_nonneg (haul_nonneg _ _ _) (mul_nonneg hM hM')
  have h5 : (0 : ℝ) ≤ (2 * side g ^ 3) ^ l.length * side g ^ 3 := by positivity
  calc M * A * side g ^ 3 = (2 * side g ^ 3) ^ l.length * side g ^ 3 * (haul g x l * (M * M')) := by
        rw [hA]; ring
    _ ≤ 2 * ((2 * side g ^ 3) ^ l.length * side g ^ 3 * (haul g x l * (M * M'))) := by
        linarith [mul_nonneg h5 h4]
    _ = _ := by rw [pow_succ]; ring

/-- The weight of a mark: the normalization of the chain without the coefficient. -/
def pace (α : ℝ) (q : ι → ℕ) (s : V → ι) (v : V) : ℝ :=
  Mass.norm (fun i => width (q i)) (fun i => length (q i)) (s v) / α

theorem norm_eq (q : ι → ℕ) (i : ι) : Mass.norm (fun i => width (q i)) (fun i => length (q i)) i =
    (2 * (q i * Real.log 2) * width (q i) ^ 2)⁻¹ := by rw [Mass.norm, log_shape]

theorem norm_nonneg' (q : ι → ℕ) (i : ι) :
    0 ≤ Mass.norm (fun i => width (q i)) (fun i => length (q i)) i := by
  rw [norm_eq]
  have := Real.log_pos one_lt_two
  positivity

theorem pace_nonneg {α : ℝ} (hα : 0 < α) (q : ι → ℕ) (s : V → ι) (v : V) : 0 ≤ pace α q s v :=
  div_nonneg (norm_nonneg' q _) hα.le

/-- One mark weighs at most a multiple of its share of the tube. -/
theorem pace_le {α : ℝ} (hα : 0 < α) {q : ι → ℕ} {s : V → ι} {v : V} (h1 : 1 ≤ q (s v))
    (h2 : 2 * q (s v) ≤ g) : pace α q s v * side g ^ 3 ≤
      (α * Real.log 2)⁻¹ * share (side g) (2 ^ (g - 2 * q (s v))) (q (s v)) := by
  have hl := Real.log_pos one_lt_two
  have hs := side_pos g
  set p := q (s v)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast h1
  have hw : width p = side g * ((2 ^ (g - 2 * p) : ℕ) : ℝ) := by
    have h3 := extent_side (g := g) (q := p) h2 0
    have h4 : extent g p 0 = 2 ^ (g - 2 * p) := rfl
    have h5 : Mass.sides (width p) (length p) 0 = width p := rfl
    rw [h4, h5] at h3
    exact h3.symm
  have hr : (0 : ℝ) < ((2 ^ (g - 2 * p) : ℕ) : ℝ) := by positivity
  rw [pace, norm_eq, share]
  change (2 * (p * Real.log 2) * width p ^ 2)⁻¹ / α * side g ^ 3 ≤ _
  rw [hw]
  generalize ((2 ^ (g - 2 * p) : ℕ) : ℝ) = r at hr
  have h3 : (2 * ((p : ℝ) * Real.log 2) * (side g * r) ^ 2)⁻¹ / α * side g ^ 3 =
      (α * Real.log 2)⁻¹ * (side g / r ^ 2) * (2 * p : ℝ)⁻¹ := by field_simp
  have h4 : (α * Real.log 2)⁻¹ * (side g / (r ^ 2 * (p + 1))) =
      (α * Real.log 2)⁻¹ * (side g / r ^ 2) * (p + 1 : ℝ)⁻¹ := by field_simp
  rw [h3, h4]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end

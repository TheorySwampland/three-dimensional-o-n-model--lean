module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Pair

/-!
# Three spins inside a conditioned cube

The farther marked site is resampled at half the marked scale. The two
other sites use half their separation, capped at that scale. At zero
or nearest-neighbor separation we keep only the first resampling.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Dose (arm arm_translate arm_nonneg)
open Shell

namespace SmallWindow

variable {a b y : Site} {R r t n : ℕ} {D E Ω : Finset Site}

/-- Half the available separation, rounded down and capped by the marked scale. -/
def closeRadius (R : ℕ) (v : Site) : ℕ := min (R / 2) (⌊‖v‖⌋₊ / 2)

theorem closeRadius_le (R : ℕ) (v : Site) : closeRadius R v ≤ R / 2 := min_le_left _ _

theorem closeRadius_dist (R : ℕ) (v : Site) :
    2 * (closeRadius R v : ℝ) ≤ ‖v‖ := by
  have hu : 2 * closeRadius R v ≤ ⌊‖v‖⌋₊ := by unfold closeRadius; omega
  exact le_trans (by exact_mod_cast hu) (Nat.floor_le (norm_nonneg v))

private theorem dist_move {y x : Site} (hy : y ∈ move x (box r)) : ‖y - x‖ ≤ (r : ℝ) := by
  obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hy
  change x + v = y at he
  rw [← he, add_sub_cancel_left]
  exact mem_box_norm.mp hv

private theorem boxes_disjoint (hd : (r : ℝ) + 1 + (t : ℝ) < ‖a - b‖) :
    Disjoint (neighborhood (move a (box r))) (move b (box t)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hx := XY.Current.Packing.neighborhood_move_subset a _ hv
  have hy : v ∈ move a (box (r + 1)) :=
    Finset.map_subset_map.mpr (Activation.neighborhood_box _) hx
  have hh := norm_sub_le_norm_sub_add_norm_sub a v b
  rw [norm_sub_rev a v] at hh
  exact hd.not_ge (hh.trans (add_le_add (by simpa using dist_move hy) (dist_move hv')))

private theorem spin_abs (σ : SpinConfiguration 2) (x : Site) (i : Fin 2) :
    |(σ x).val i| ≤ 1 :=
  (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (σ x).val i).trans_eq
    (norm_eq_of_mem_sphere _))

private theorem update_bound (Ω : Finset Site) (X : Observable) {A : ℝ} (h : ∀ τ, |X τ| ≤ A)
    (σ : SpinConfiguration 2) : |gibbsAverage Ω X σ| ≤ A := by
  simpa only [gibbsAverage, probReal_univ, mul_one, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := X) (μ := (updateLaw betaChi Ω σ).toMeasure)
      (C := A) (Eventually.of_forall fun τ => (Real.norm_eq_abs (X τ)).le.trans (h τ))

private theorem update_pair (a b : Site) (i j : Fin 2) (Ω : Finset Site)
    (σ : SpinConfiguration 2) :
    |gibbsAverage Ω (fun τ => (τ a).val i * (τ b).val j) σ| ≤ 1 := by
  refine update_bound _ _ (fun τ => ?_) σ
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (spin_abs τ a i)).trans (spin_abs τ b j)

private theorem update_separate (hd : D ⊆ Ω) (he : E ⊆ Ω)
    (hde : Disjoint (neighborhood D) E) (ha : a ∈ D) (hb : b ∈ E) (hy : y ∈ E)
    (i j : Fin 2) {H : ℝ}
    (hp : ∀ σ, |gibbsAverage E (fun τ => (τ b).val i * (τ y).val j) σ| ≤ H)
    (σ : SpinConfiguration 2) :
    |gibbsAverage Ω (fun τ => (τ a).val i * ((τ b).val i * (τ y).val j)) σ| ≤
      arm betaChi D a * H := by
  have hX := coordinate_bounded a i
  have hY := (coordinate_bounded b i).mul (coordinate_bounded y j)
  rw [Arm.separate hd he hde hX hY (fun _ _ hu => by rw [hu _ ha])
    (fun _ _ hu => by rw [hu _ hb, hu _ hy])]
  apply update_bound _ _ _ σ
  intro τ
  rw [abs_mul]
  exact mul_le_mul (Arm.single ha i τ) (hp τ) (abs_nonneg _)
    (arm_nonneg NonGaussian.Threshold.betaChi_pos.le ha)

private theorem update_close (R : ℕ) (b y : Site) (i j : Fin 2) (σ : SpinConfiguration 2) :
    let q := closeRadius R (b - y)
    |gibbsAverage (move b (box (q - 1)) ∪ move y (box (q - 1)))
      (fun τ => (τ b).val i * (τ y).val j) σ| ≤ armCost q ^ 2 := by
  intro q
  by_cases hq : q = 0
  · rw [armCost, ite_eq_left hq, one_pow]
    exact update_pair _ _ _ _ _ _
  have ht : ((q - 1 : ℕ) : ℝ) + 1 + ((q - 1 : ℕ) : ℝ) < ‖b - y‖ := by
    have hl : 2 * (q : ℝ) ≤ ‖b - y‖ := closeRadius_dist _ _
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith only [hl]
  have hp := Arm.two Finset.subset_union_left Finset.subset_union_right (boxes_disjoint ht)
    (Arm.center _ _) (Arm.center _ _) i j σ
  rw [armCost, ite_eq_right hq, sq]
  simpa only [arm_translate] using hp

/-- The first site has at least the marked scale to spare relative to
each of the other two. The latter can be equal. -/
theorem update_triple (ha : a ∈ box t) (hb : b ∈ box t) (hy : y ∈ box t)
    (hn : t + R ≤ n) (hab : (R : ℝ) ≤ ‖a - b‖) (hay : (R : ℝ) ≤ ‖a - y‖)
    (i j : Fin 2) (σ : SpinConfiguration 2) :
    |gibbsAverage (box (n - 1)) (fun τ => (τ a).val i * ((τ b).val i * (τ y).val j)) σ| ≤
      armCost (R / 2) * armCost (closeRadius R (b - y)) ^ 2 := by
  let q := closeRadius R (b - y)
  have hq : q ≤ R / 2 := closeRadius_le _ _
  by_cases hr : R / 2 = 0
  · have hz : closeRadius R (b - y) = 0 := Nat.eq_zero_of_le_zero (hq.trans_eq hr)
    simp only [hr, hz, armCost, ite_true, one_pow, one_mul]
    refine update_bound _ _ (fun τ => ?_) σ
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (spin_abs τ a i)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (spin_abs τ b i)).trans (spin_abs τ y j))
  let r := R / 2 - 1
  have hlt : (r : ℝ) + 1 + ((q - 1 : ℕ) : ℝ) < R := by
    exact_mod_cast (show r + 1 + (q - 1) < R by unfold r; omega)
  have hd : Disjoint (neighborhood (move a (box r)))
      (move b (box (q - 1)) ∪ move y (box (q - 1))) :=
    Finset.disjoint_union_right.mpr
      ⟨boxes_disjoint (hlt.trans_le hab), boxes_disjoint (hlt.trans_le hay)⟩
  have hu := update_separate
    (Arm.move_subset ha (show t + r ≤ n - 1 by unfold r; omega))
    (Finset.union_subset (Arm.move_subset hb (by omega)) (Arm.move_subset hy (by omega)))
    hd (Arm.center _ _) (Finset.mem_union_left _ (Arm.center _ _))
    (Finset.mem_union_right _ (Arm.center _ _)) i j (update_close R b y i j) σ
  rw [armCost, ite_eq_right hr]
  simpa only [arm_translate] using hu

/-- Only one of the two near-site charges is needed for a given site
`y`. Their sum is convenient for subsequent integration over `y`. -/
theorem prediction_triple (ha : a ∈ box t) (hb : b ∈ box t) (hy : y ∈ box t)
    (hn : t + R ≤ n) (hab : 2 * (R : ℝ) ≤ ‖a - b‖) (i j : Fin 2) :
    prediction (fun τ => (τ a).val i * (τ b).val i * (τ y).val j) n ≤
      armCost (R / 2) * (armCost (closeRadius R (a - y)) ^ 2 +
        armCost (closeRadius R (b - y)) ^ 2) := by
  let L := armCost (R / 2) * (armCost (closeRadius R (a - y)) ^ 2 +
    armCost (closeRadius R (b - y)) ^ 2)
  have hX := ((coordinate_bounded a i).mul (coordinate_bounded b i)).mul (coordinate_bounded y j)
  have hdist : (R : ℝ) ≤ ‖a - b‖ := by linarith only [hab, norm_nonneg (a - b)]
  have he (σ : SpinConfiguration 2) :
      |gibbsAverage (box (n - 1))
        (fun τ => (τ a).val i * (τ b).val i * (τ y).val j) σ| ≤ L := by
    by_cases hay : (R : ℝ) ≤ ‖a - y‖
    · simp only [mul_assoc]
      exact (update_triple ha hb hy hn hdist hay i j σ).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (armCost_nonneg _))
    have hby : (R : ℝ) ≤ ‖b - y‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub a y b
      rw [norm_sub_rev y b] at h
      linarith only [hab, h, hay]
    have hx : (R : ℝ) ≤ ‖b - a‖ := hdist.trans_eq (norm_sub_rev a b)
    have hr (τ : SpinConfiguration 2) := mul_comm ((τ a).val i) ((τ b).val i)
    simp only [hr, mul_assoc]
    exact (update_triple hb ha hy hn hx hby i j σ).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (armCost_nonneg _))
  rw [prediction_wall hX.1]
  have hi := (hX.gibbsAverage (box (n - 1))).integrable (freeCube n)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const L) he

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end

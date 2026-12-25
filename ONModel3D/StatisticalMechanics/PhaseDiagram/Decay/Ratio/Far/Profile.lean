module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Cutoff
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Window

/-! The smooth probability at a small fraction of the scale used in
summable/loss.md (3), and windows as sums over a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open MeasureTheory
open Duration (Window window windowed two)
open Radial (cutoff square rad)

/-- The mass of the profile before normalization. -/
def total (r : ℕ) : ℝ := ∑ x ∈ box r, cutoff (r / 2) x

/-- A smooth probability on the sites of a box of radius `r`. -/
def seed (r : ℕ) : Window := ∑ x ∈ box r, Finsupp.single x (cutoff (r / 2) x / total r)

theorem box_quarter (r : ℕ) {x : Site} (hx : x ∈ box (r / 4)) : cutoff (r / 2) x = 1 := by
  have h1 : 4 * rad x ≤ r := by have := Radial.mem_box_iff.mp hx; omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : square x = 0 := by
      rw [Radial.rad_eq_zero.mp (by omega : rad x = 0), Radial.square_zero]
    exact Real.smoothTransition.one_of_one_le (by rw [h0]; norm_num)
  · have h2 : 4 * (rad x : ℝ) ≤ r := by exact_mod_cast h1
    refine Radial.cutoff_one (by positivity) ?_
    nlinarith [Radial.square_le x, Nat.cast_nonneg (α := ℝ) (rad x)]

theorem total_lower (r : ℕ) : 1 ≤ total r ∧ (r:ℝ) ^ 3 / 64 ≤ total r := by
  have hs : ((box (r / 4)).card : ℝ) ≤ total r := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (s := box (r / 4)) (fun x hx => ?_) fun x _ _ => Radial.cutoff_nonneg _ x)
    · rw [box_quarter r hx, Nat.cast_one]
    · rw [Radial.mem_box_iff] at hx ⊢
      omega
  rw [Radial.card_box] at hs
  have h1 : (r:ℝ) / 4 ≤ 2 * ((r / 4 : ℕ) : ℝ) + 1 := by
    have : r ≤ 4 * (r / 4) + 3 := by omega
    have : (r:ℝ) ≤ 4 * ((r / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith [Nat.cast_nonneg (α := ℝ) (r / 4)]
  constructor
  · refine le_trans ?_ hs
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (r / 4)])
  · refine le_trans ?_ hs
    calc (r:ℝ) ^ 3 / 64 = (r / 4 : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 3

theorem seed_apply (r : ℕ) (x : Site) :
    seed r x = if x ∈ box r then cutoff (r / 2) x / total r else 0 := by
  classical
  rw [seed, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem seed_nonneg (r : ℕ) (x : Site) : 0 ≤ seed r x := by
  rw [seed_apply]
  split_ifs
  · exact div_nonneg (Radial.cutoff_nonneg _ x) (by linarith [(total_lower r).1])
  · rfl

theorem seed_le (r : ℕ) (x : Site) : seed r x * r ^ 3 ≤ 64 := by
  have h1 := (total_lower r).1
  have h2 := (total_lower r).2
  rw [seed_apply]
  split_ifs
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (Radial.cutoff_le_one (r / 2) x) (by positivity : (0:ℝ) ≤ r ^ 3)
    linarith
  · norm_num

theorem seed_support (r : ℕ) : (seed r).support ⊆ box r := by
  intro x hx
  by_contra h
  exact Finsupp.mem_support_iff.mp hx (by rw [seed_apply, ite_eq_right h])

theorem sum_seed {r : ℕ} {B : Finset Site} (hB : box r ⊆ B) : ∑ x ∈ B, seed r x = 1 := by
  rw [← Finset.sum_subset hB fun x _ hx => by rw [seed_apply, ite_eq_right hx]]
  rw [Finset.sum_congr rfl fun x hx => (seed_apply r x).trans (ite_eq_left hx), ← Finset.sum_div]
  exact div_self (by linarith [(total_lower r).1] : total r ≠ 0)

theorem isSource_seed (r : ℕ) : IsSource (seed r) r where
  nonneg := fun x => seed_nonneg r x
  total := by
    rw [Finsupp.sum_of_support_subset _ (seed_support r) _ fun _ _ => rfl]
    exact sum_seed le_rfl
  support := seed_support r

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem window_eq {w : Window} {B : Finset Site} (h : w.support ⊆ B) :
    window i j w = Tensor.field i j B w := by
  funext σ
  exact Finset.sum_subset h fun x _ hx => by
    simp [Finsupp.notMem_support_iff.mp hx]

/-- The two-point function of windows as a sum over a box. -/
theorem two_sum (ht : IsTranslationInvariant ν) {p w : Window} {B : Finset Site}
    (hp : p.support ⊆ B) (hw : w.support ⊆ B) :
    two i j ν p w = ∑ x ∈ B, p x * ∑ y ∈ B, w y * charge i j 1 ν (y - x) := by
  rw [two_eq, second, re_integral (continuous_second i j p w), window_eq hp, window_eq hw,
    Tensor.integral_pair, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Growth.table_pair ht]; ring

theorem windowed_sum {p w : Window} {B : Finset Site} (hp : p.support ⊆ B) (hw : w.support ⊆ B) :
    windowed i j ν {p, p} {w, w} = ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      p u * p v * w x * w y * Growth.table i j ν {u, v} {x, y} := by
  rw [windowed_eq, fourth, re_integral (continuous_fourth i j p w w), window_eq hp, window_eq hw,
    ← Tensor.integral_four]
  exact integral_congr_ae (.of_forall fun σ => by simp only [map_mul, sq])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end

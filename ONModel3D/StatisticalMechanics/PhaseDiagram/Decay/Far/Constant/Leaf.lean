module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Pair

/-! The smoothed labels of an inner scale and their sizes. The width of the smoothing is the
fraction `1 / w` of the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window windowed two)
open Ratio (IsSource wave bump abs_wave_le)
open Ratio.Trace (slide slide_apply slide_nonneg slide_support)
open Ratio.Far (seed seed_nonneg seed_le seed_support sum_seed wave_support)
open Settle (two_box exists_source two_source)
open Fourth (cube cube_apply cube_nonneg)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The smoothed label at a site. -/
def leaf (a w : ℕ) (x : Site) : Window := slide x (seed (2 ^ a / w))

/-- The common bound of the smoothed labels in the inner box. -/
def roof (a w : ℕ) : Window := (512 * (w:ℝ) ^ 3 / 8 ^ a) • cube (2 ^ (a + 1))

theorem leaf_window (a w : ℕ) (x : Site) (σ : SpinConfiguration N) : window i j (leaf a w x) σ =
    ∑ y ∈ box (2 ^ a / w), (seed (2 ^ a / w) y : ℂ) * coord i j (σ (x + y)) := by
  rw [leaf, window, slide, Finsupp.sum_mapDomain_index (by simp) fun x r s => by push_cast; ring,
    Finsupp.sum_of_support_subset _ (seed_support _) _ (by simp)]
  exact sum_congr rfl fun y _ => by rw [add_comm x y]

theorem leaf_nonneg (a w : ℕ) (x : Site) : 0 ≤ leaf a w x := slide_nonneg _ (seed_nonneg _)

theorem leaf_source {a w : ℕ} {x : Site} (hx : x ∈ box (2 ^ a)) :
    IsSource (leaf a w x) (2 ^ (a + 1)) where
  nonneg := leaf_nonneg a w x
  total := by
    rw [leaf, slide, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    rw [Finsupp.sum_of_support_subset _ (seed_support _) _ (by simp)]
    exact sum_seed subset_rfl
  support := (slide_support (seed_support _) hx).trans (Ratio.box_mono (by
    have := Nat.div_le_self (2 ^ a) w
    rw [pow_succ]; omega))

theorem leaf_le {a w : ℕ} (hw : 1 ≤ w) (ha : w ≤ 2 ^ a) (x y : Site) :
    leaf a w x y ≤ 512 * (w:ℝ) ^ 3 / 8 ^ a := by
  rw [leaf, slide_apply]
  set r := 2 ^ a / w with hr
  have h1 : 1 ≤ r := (Nat.one_le_div_iff (by omega)).mpr ha
  have h2 : 2 ^ a ≤ 2 * w * r := by
    have := Nat.lt_mul_div_succ (2 ^ a) (by omega : 0 < w)
    rw [← hr] at this
    nlinarith
  have h3 : (2:ℝ) ^ a ≤ 2 * w * r := by exact_mod_cast h2
  have h4 := seed_le r (y - x)
  have h5 := seed_nonneg r (y - x)
  rw [le_div_iff₀ (by positivity), show (8:ℝ) ^ a = (2 ^ a) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  calc _ ≤ seed r (y - x) * (2 * w * r) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 3) h5
    _ = 8 * (w:ℝ) ^ 3 * (seed r (y - x) * r ^ 3) := by ring
    _ ≤ 8 * (w:ℝ) ^ 3 * 64 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem roof_nonneg (a w : ℕ) : 0 ≤ roof a w := fun x => by
  rw [roof, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (cube_nonneg _ x)

theorem roof_le (a w : ℕ) (x : Site) : roof a w x ≤ 512 * (w:ℝ) ^ 3 / 8 ^ a := by
  rw [roof, Finsupp.smul_apply, smul_eq_mul, cube_apply]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; positivity

theorem roof_support (a w : ℕ) : (roof a w).support ⊆ box (2 ^ (a + 1)) :=
  Finsupp.support_smul.trans Finsupp.support_onFinset_subset

theorem leaf_roof {a w : ℕ} (hw : 1 ≤ w) (ha : w ≤ 2 ^ a) {x : Site} (hx : x ∈ box (2 ^ a)) :
    leaf a w x ≤ roof a w := fun y => by
  rw [roof, Finsupp.smul_apply, smul_eq_mul, cube_apply]
  split_ifs with hy
  · rw [mul_one]; exact leaf_le hw ha x y
  · rw [mul_zero, Finsupp.notMem_support_iff.mp fun h => hy ((leaf_source hx).support h)]

/-- The size of two smoothed labels. -/
theorem two_leaf (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {a w : ℕ} {x : Site}
    (hx : x ∈ box (2 ^ a)) :
    two i j ν (leaf a w x) (roof a w) ≤ 1536000000 * (w:ℝ) ^ 3 / 2 ^ a := by
  refine (two_box h hij (leaf_source hx) le_rfl (roof_nonneg a w) (roof_support a w)
    (roof_le a w)).2.trans (le_of_eq ?_)
  rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow, pow_succ (4:ℝ) a]
  field_simp; ring

/-- The size of a far leg against the smoothed labels. -/
theorem two_bulk (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (w q : ℕ) (hq : 11 ≤ q) :
    ∃ B : ℝ, ∀ a n : ℕ, a + q ≤ n → two i j ν (bulk n) (roof a w) ≤ B := by
  have hC := curvature_nonneg bump
  refine ⟨27 * (512 * (w:ℝ) ^ 3 * 8 ^ q) * (36000000 * curvature bump), fun a n hn => ?_⟩
  have hB : 0 ≤ 27 * (512 * (w:ℝ) ^ 3 * 8 ^ q) * (36000000 * curvature bump) := by positivity
  rw [Triangle.two_comm (Growth.reflected h).2.1 hij]
  by_cases h0 : roof a w = 0
  · have h1 := two_source (i := i) (j := j) (ν := ν) 0 (bulk n) 0
    rw [smul_zero, zero_mul] at h1
    rw [h0, h1]; exact hB
  have hr : 2 ^ (a + 1) ≤ 2 ^ (a + q) / 1000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 2 ^ (a + 1) * 1000 ≤ 2 ^ (a + 1) * 2 ^ 10 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (a + 11) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨t, p, ht, htc, hp, he⟩ := exists_source (m := a + q) (c := 512 * (w:ℝ) ^ 3 * 8 ^ q)
    (roof_nonneg a w) ((roof_support a w).trans (Ratio.box_mono hr))
    (fun x => (roof_le a w x).trans_eq (by rw [pow_add]; field_simp)) h0
  have hs : (bulk n).support ⊆ box (2 ^ (n + 2)) := fun x hx => by
    refine wave_support n (Finsupp.mem_support_iff.mpr fun h1 => Finsupp.mem_support_iff.mp hx ?_)
    rw [bulk_apply, h1, abs_zero]
  have h2 := two_box h hij hp (k := n + 2) ((Nat.div_le_self _ _).trans
    (Nat.pow_le_pow_right two_pos (by omega))) (bulk_nonneg n) hs
    fun x => (bulk_apply n x).trans_le (abs_wave_le n x)
  have e : 750000 * (3 * curvature bump / 4 ^ n) * 4 ^ (n + 2) = 36000000 * curvature bump := by
    rw [pow_add]; field_simp; ring
  rw [e] at h2
  rw [he, two_source]
  exact mul_le_mul htc h2.2 h2.1 (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end

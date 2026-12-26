module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Smooth.Lower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum

/-! Averaged square of the two-point function. Translation and Jensen keep the
bound uniform even as the smoothing window shrinks to a single site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (two unit)
open Constant (leaf leaf_source)
open Ratio.Far (seed seed_nonneg seed_le seed_support sum_seed)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

/-- Jensen's inequality for a finite convex combination of pointwise functions. -/
theorem average_square {ι κ : Type*} (S : Finset ι) (T : Finset κ) {p : ι → ℝ} {q : κ → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ j ∈ T, 0 ≤ q j) (h1 : ∑ j ∈ T, q j = 1)
    (F : ι → κ → ℝ) {A : ℝ} (hF : ∀ j ∈ T, ∑ i ∈ S, p i * F i j ^ 2 ≤ A) :
    ∑ i ∈ S, p i * (∑ j ∈ T, q j * F i j) ^ 2 ≤ A := by
  have hs (i : ι) : (∑ j ∈ T, q j * F i j) ^ 2 ≤ ∑ j ∈ T, q j * F i j ^ 2 := by
    set x := ∑ j ∈ T, q j * F i j with hx
    have h0 : 0 ≤ ∑ j ∈ T, q j * (F i j - x) ^ 2 :=
      sum_nonneg fun j hj => mul_nonneg (hq _ hj) (sq_nonneg _)
    have e : ∑ j ∈ T, q j * (F i j - x) ^ 2 =
        ∑ j ∈ T, q j * F i j ^ 2 - 2 * x * x + x ^ 2 := by
      calc _ = ∑ j ∈ T, (q j * F i j ^ 2 - 2 * x * (q j * F i j) + q j * x ^ 2) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← hx, h1, one_mul]
    linarith
  calc _ ≤ ∑ i ∈ S, p i * ∑ j ∈ T, q j * F i j ^ 2 :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i) (hp i hi)
    _ = ∑ j ∈ T, q j * ∑ i ∈ S, p i * F i j ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ j ∈ T, q j * A := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hF j hj) (hq j hj)
    _ = A := by rw [← sum_mul, h1, one_mul]

theorem charge_square (h : BoundaryState β ν) (hij : i ≠ j)
    {R : ℕ} (hR : 1 ≤ R) {y : Site} (hy : y ∈ box (3 * R)) :
    ∑ x ∈ box R, seed R x * charge i j 1 ν (x - y) ^ 2 ≤ (200000 / (R : ℝ)) ^ 2 := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : (0:ℝ) < R := by linarith
  let g (d : ℕ) := (1500 * (1 / (1 + (d:ℝ)))) ^ 2
  have hg (d : ℕ) : 0 ≤ g d := sq_nonneg _
  have he (d : ℕ) : (1 + (d:ℝ)) ^ 2 * g d = 1500 ^ 2 := by
    simp only [g]; field_simp
  have hB : ∑ z ∈ box (2 * (3 * R)), g (radius z) ≤ 26 * (7 * R * 1500 ^ 2) := by
    refine (box_radial hg _).trans ?_
    simp only [he, sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith
  calc _ ≤ ∑ x ∈ box R, 64 / (R:ℝ) ^ 3 * g (radius (x - y)) := by
        refine sum_le_sum fun x _ => mul_le_mul
          ((le_div_iff₀ (by positivity)).mpr (seed_le R x)) ?_ (sq_nonneg _) (by positivity)
        have h1 := Quiet.charge_point h hij (x - y)
        rw [rad_eq_radius] at h1
        exact pow_le_pow_left₀ (Growth.charge_nonneg h hij 1 (x - y)) h1 _
    _ ≤ 64 / (R:ℝ) ^ 3 * (26 * (7 * R * 1500 ^ 2)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (Ratio.box_mono (show R ≤ 3 * R by omega))
          (fun z _ _ => hg _)).trans ((sum_translate (fun z => g (radius z)) (fun z => hg _) hy).trans hB)
    _ ≤ _ := by field_simp; norm_num

theorem leaf_site (h : BoundaryState β ν) (m w : ℕ) (x y : Site) :
    two i j ν (unit y) (leaf m w x) = ∑ u ∈ box (2 ^ m / w), seed (2 ^ m / w) u *
      charge i j 1 ν (x - (y - u)) := by
  rw [unit_sum h.stationary]
  change (leaf m w x).sum (fun z b => b * charge i j 1 ν (z - y)) = _
  rw [leaf, Ratio.Trace.slide, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by ring,
    Finsupp.sum_of_support_subset _ (seed_support _) _ (by simp)]
  exact sum_congr rfl fun u _ => by rw [show u + x - y = x - (y - u) by abel]

theorem leaf_square (h : BoundaryState β ν) (hij : i ≠ j)
    {m : ℕ} (w : ℕ) {y : Site} (hy : y ∈ box (2 ^ m)) :
    ∑ x ∈ box (2 ^ m), seed (2 ^ m) x * two i j ν (leaf m w x) (leaf m w y) ^ 2 ≤
      (200000 / (2:ℝ) ^ m) ^ 2 := by
  have e (x : Site) : two i j ν (leaf m w x) (leaf m w y) =
      ∑ z ∈ (leaf m w y).support, leaf m w y z * two i j ν (unit z) (leaf m w x) := by
    rw [Triangle.two_comm (Growth.reflected h).2.1 hij]
    exact Backward.Double.two_window (i := i) (j := j) (ν := ν) _ _
  simp only [e]
  refine average_square _ _ (fun x _ => seed_nonneg _ x)
    (fun z _ => Constant.leaf_nonneg m w y z) (leaf_source (w := w) hy).total
    (fun x z => two i j ν (unit z) (leaf m w x)) (fun z hz => ?_)
  simp only [leaf_site h]
  refine average_square _ _ (fun x _ => seed_nonneg _ x) (fun u _ => seed_nonneg _ u)
    (sum_seed subset_rfl) (fun x u => charge i j 1 ν (x - (z - u))) fun u hu => ?_
  have hz' := (leaf_source (w := w) hy).support hz
  have hu' := Ratio.box_mono (Nat.div_le_self (2 ^ m) w) hu
  have hb := sub_mem_box hz' hu'
  rw [pow_succ, show 2 ^ m * 2 + 2 ^ m = 3 * 2 ^ m by omega] at hb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using charge_square h hij (Nat.two_pow_pos m) hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end

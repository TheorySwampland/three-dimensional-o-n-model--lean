module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Limit

/-! The second line of summable/loss.md (3): at the scale of the source itself the
Wick property gives the full product of two single bridges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Filter MeasureTheory
open Duration (Window windowed two)
open Radial (mass)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The double mass is the product of two single ones up to the fourth cumulants. -/
theorem windowed_cumulant (ht : IsTranslationInvariant ν) {p w : Window} {B : Finset Site}
    (hp : p.support ⊆ B) (hw : w.support ⊆ B) :
    windowed i j ν {p, p} {w, w} / 2 - two i j ν p w ^ 2 =
      (∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
        p u * p v * w x * w y * Tensor.cumulant i j ν u v x y) / 2 := by
  have h1 : two i j ν p w ^ 2 = ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      p u * p v * w x * w y * (charge i j 1 ν (x - u) * charge i j 1 ν (y - v)) := by
    rw [two_sum ht hp hw, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : two i j ν p w ^ 2 = ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      p u * p v * w x * w y * (charge i j 1 ν (y - u) * charge i j 1 ν (x - v)) := by
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h3 : windowed i j ν {p, p} {w, w} = (∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
      p u * p v * w x * w y * Tensor.cumulant i j ν u v x y) +
        two i j ν p w ^ 2 + two i j ν p w ^ 2 := by
    rw [windowed_sum hp hw]
    nth_rw 1 [h1]
    rw [h2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Tensor.cumulant]
    ring
  rw [h3]
  ring

theorem seed_scale {a : ℕ} (ha : 10 ≤ a) (x : Site) :
    seed (2 ^ a / 1000) x * (2 ^ a) ^ 3 ≤ 64 * 2000 ^ 3 := by
  have h1 : (2:ℕ) ^ 10 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h2 : 2 ^ a ≤ 2000 * (2 ^ a / 1000) := by omega
  have h3 : (2:ℝ) ^ a ≤ 2000 * ((2 ^ a / 1000 : ℕ) : ℝ) := by exact_mod_cast h2
  calc _ ≤ seed (2 ^ a / 1000) x * (2000 * ((2 ^ a / 1000 : ℕ) : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 3) (seed_nonneg _ x)
    _ = 2000 ^ 3 * (seed (2 ^ a / 1000) x * ((2 ^ a / 1000 : ℕ) : ℝ) ^ 3) := by ring
    _ ≤ 2000 ^ 3 * 64 := mul_le_mul_of_nonneg_left (seed_le _ x) (by norm_num)
    _ = _ := by ring

theorem cumulant_limit (hw : Wick i j ν)
    {A : ℝ} (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a : ℕ in atTop,
      |∑ u ∈ box (4 * 2 ^ a), ∑ v ∈ box (4 * 2 ^ a), ∑ x ∈ box (4 * 2 ^ a), ∑ y ∈ box (4 * 2 ^ a),
        seed (2 ^ a / 1000) u * seed (2 ^ a / 1000) v * wave a x * wave a y *
          Tensor.cumulant i j ν u v x y| ≤ ε := by
  obtain ⟨K, hK, hb⟩ := wave_bound
  set P : ℝ := 64 * 2000 ^ 3
  have hP : 0 < P := by positivity
  set δ := ε / (P ^ 2 * (K + 1) ^ 2 * (A ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hd := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2)
  have h1 := hd.eventually (hw 4 δ hδ)
  have h2 := hd.eventually ((ha.pow 2).eventually (gt_mem_nhds (by linarith : A ^ 2 < A ^ 2 + 1)))
  filter_upwards [h1, h2, eventually_ge_atTop 10] with a h1 h2 ha
  have hR : (0:ℝ) < 2 ^ a := by positivity
  have h4 : (4:ℝ) ^ a = (2 ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set f : Site → ℝ := fun x => seed (2 ^ a / 1000) x * (2 ^ a) ^ 3 / P
  set k : Site → ℝ := fun x => wave a x * (2 ^ a) ^ 2 / (K + 1)
  have hf (x : Site) : |f x| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (seed_nonneg _ x) (by positivity)) hP.le),
      div_le_one hP]
    exact seed_scale ha x
  have hk (x : Site) : |k x| ≤ 1 := by
    have := hb a x
    rw [h4, le_div_iff₀ (by positivity)] at this
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 ^ a) ^ 2),
      abs_of_pos (by linarith : 0 < K + 1), div_le_one (by linarith)]
    linarith
  have h5 := h1 f f k k hf hf hk hk
  push_cast at h5 h2
  set c := P ^ 2 * (K + 1) ^ 2 / (2 ^ a) ^ 10 with hc
  have h6 : ∑ u ∈ box (4 * 2 ^ a), ∑ v ∈ box (4 * 2 ^ a), ∑ x ∈ box (4 * 2 ^ a),
      ∑ y ∈ box (4 * 2 ^ a), seed (2 ^ a / 1000) u * seed (2 ^ a / 1000) v * wave a x * wave a y *
          Tensor.cumulant i j ν u v x y =
      c * ∑ u ∈ box (4 * 2 ^ a), ∑ v ∈ box (4 * 2 ^ a), ∑ x ∈ box (4 * 2 ^ a),
        ∑ y ∈ box (4 * 2 ^ a), f u * f v * k x * k y * Tensor.cumulant i j ν u v x y := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hK1 : K + 1 ≠ 0 := by positivity
    simp only [f, k, hc]
    field_simp
  rw [h6, abs_mul, abs_of_pos (by positivity : 0 < c)]
  calc _ ≤ c * (δ * ((2 ^ a) ^ 6 * axial i j ν (2 ^ a)) ^ 2) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = P ^ 2 * (K + 1) ^ 2 * δ * (2 ^ a * axial i j ν (2 ^ a)) ^ 2 := by
        simp only [hc]; field_simp
    _ ≤ P ^ 2 * (K + 1) ^ 2 * δ * (A ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
    _ = ε := by simp only [δ]; field_simp

/-- The second line of summable/loss.md (3). -/
theorem square_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hn : Newtonian i j ν)
    (hw : Wick i j ν) {A : ℝ} (hA : 0 < A)
    (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, |windowed i j ν {seed (2 ^ a / 1000), seed (2 ^ a / 1000)}
      {wave a, wave a} / 2 - (A * (mass / 2)) ^ 2| ≤ ε := by
  set v := A * (mass / 2)
  have hv : 0 < v := mul_pos hA (half_pos Radial.mass_pos)
  filter_upwards [cumulant_limit hw ha hε, two_limit h hij hn hA ha
    (ε := min v (ε / (6 * v))) (by positivity)] with a h1 h2
  have h2 : |two i j ν (seed (2 ^ a / 1000)) (wave a) - v| ≤ min v (ε / (6 * v)) := h2 a le_rfl
  have hB : box (2 ^ a / 1000) ⊆ box (4 * 2 ^ a) := fun x hx => by
    rw [Radial.mem_box_iff] at hx ⊢
    omega
  have hW : (wave a).support ⊆ box (4 * 2 ^ a) := by
    have := wave_support a
    rwa [show 2 ^ (a + 2) = 4 * 2 ^ a by ring] at this
  have h3 := windowed_cumulant (i := i) (j := j) h.stationary ((seed_support _).trans hB) hW
  set V := two i j ν (seed (2 ^ a / 1000)) (wave a)
  have h4 : |V ^ 2 - v ^ 2| ≤ ε / 2 := by
    have h5 := h2.trans (min_le_left _ _)
    have h6 := h2.trans (min_le_right _ _)
    have h7 : |V + v| ≤ 3 * v := by
      rw [abs_le] at h5 ⊢
      constructor <;> linarith
    calc |V ^ 2 - v ^ 2| = |V - v| * |V + v| := by rw [← abs_mul]; congr 1; ring
      _ ≤ ε / (6 * v) * (3 * v) := mul_le_mul h6 h7 (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp; norm_num
  rw [abs_le] at h1 h4 ⊢
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end

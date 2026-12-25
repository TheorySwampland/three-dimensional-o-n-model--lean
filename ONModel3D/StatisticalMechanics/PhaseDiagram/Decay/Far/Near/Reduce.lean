module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Statement
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel

/-! The strong prediction at single outer points from its lattice input,
non-gaussianity/arrival/flux.md (1): the ordinary charge is subtracted with the ratio of the
two readings by the Laplace window, and the energies of the shells tend to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open Filter Finset MeasureTheory
open Duration (Window window unit two)
open Infrared (step)
open Radial (rad lap excess shell)
open Ratio (IsLocal against sixfold wave continuous_window)
open Tensor (point)
open Energy
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem two_sum_charge (h : Threshold.BoundaryState β ν) (n : ℕ) :
    two i j ν (unit 0) (wave n) = (wave n).sum fun x c => c * charge i j 1 ν x := by
  rw [← Triangle.against_source, against_sum (continuous_window i j _)]
  simp only [against_charge h]

/-- The ordinary charge has a positive reading at all late scales. -/
theorem two_lower (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop, τ ≤ two i j ν (unit 0) (wave n) := by
  obtain ⟨⟨A, hA, ha⟩, hn, _⟩ := Frame.frame hN h hij hq
  have hm : 0 < A * (Radial.mass / 2) := mul_pos hA (half_pos Radial.mass_pos)
  refine ⟨A * (Radial.mass / 2) / 2, half_pos hm, ?_⟩
  filter_upwards [Ratio.Far.point_limit h hij hn hA ha (half_pos hm)] with n h1
  have h2 := h1 0 (Radial.mem_box_iff.mpr (by simp))
  simp only [sub_zero] at h2
  rw [two_sum_charge h, Finsupp.sum_of_support_subset (wave n) (Ratio.Far.wave_support n)
    (fun x c => c * charge i j 1 ν x) fun x _ => zero_mul _]
  linarith [(abs_le.mp h2).1]

theorem point_rad {R : ℕ} (hR : 0 < R) (x : Site) :
    rad x ≤ ‖point R x‖ * R ∧ ‖point R x‖ * R ≤ 2 * rad x := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  constructor
  · obtain ⟨k, hk⟩ := Radial.exists_rad x
    rw [← div_le_iff₀ hR']
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (point R x) k)
    rw [Tensor.point_apply, Real.norm_eq_abs, abs_div, abs_of_pos hR', ← hk, Nat.cast_natAbs,
      Int.cast_abs]
  · rw [← le_div_iff₀ hR', mul_div_assoc]
    refine Tensor.norm_le_of_apply (by positivity) fun l => ?_
    rw [Tensor.point_apply, abs_div, abs_of_pos hR']
    exact div_le_div_of_nonneg_right (Radial.abs_le_rad x l) hR'.le

theorem lap_combine (s q : ℝ) (f g : Site → ℝ) (x : Site) :
    lap (fun x => s * (f x - q * g x)) x = s * (lap f x - q * lap g x) := by
  simp only [lap, Fin.sum_univ_three]
  ring

/-- The strong prediction with the size of the reflected squares. -/
theorem sixfold_near (hA : Analytic) (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν)
    (hij : i ≠ j) (hq : Combine.Quadratic ν) (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, ∀ U : SpinConfiguration N → ℂ, IsLocal i j U (2 ^ m) →
      ∀ y : Site, a * 2 ^ n ≤ rad y → rad y ≤ b * 2 ^ n →
        |against i j ν U (unit y) - charge i j 1 ν y / two i j ν (unit 0) (wave n) *
          against i j ν U (wave n)| ≤ ε * √(sixfold ν U (2 ^ (m + 2))) / 2 ^ n := by
  obtain ⟨C, hC, hu⟩ := exists_bound h hij
  obtain ⟨C₁, hC₁, hc⟩ := exists_charge h hij
  obtain ⟨C₂, hC₂, hr⟩ := exists_reading_bound h hij
  obtain ⟨τ, hτ, ht⟩ := two_lower hN h hij hq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ht
  set C₃ := C + C₂ / τ * C₁
  have hC₃ : 0 < C₃ := by positivity
  obtain ⟨η, hη, M, m₀, hg⟩ := hA a b (ε / C₃) ha (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((summable_energy h i j).tendsto_atTop_zero.eventually (ge_mem_nhds (sq_pos_of_pos hη)))
  refine ⟨M + 8, m₀ + n₀ + k₀ + 3, fun m hm n hn U hU y hy hy' => ?_⟩
  set B := √(sixfold ν U (2 ^ (m + 2)))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  set F := against i j ν U (wave n)
  set T := two i j ν (unit 0) (wave n)
  have hT : τ ≤ T := hn₀ n (by omega)
  have hT0 : 0 < T := hτ.trans_le hT
  have hF : |F / T| ≤ C₂ / τ * B := by
    rw [abs_div, abs_of_pos hT0, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (hr U m n hU (by omega) (by omega)) hτ hT
  let g (x : Site) : ℝ := against i j ν U (unit x) - F / T * charge i j 1 ν x
  -- one bound for the observable and the subtracted charge
  have hadd {f e E s : ℝ} (hE : 0 ≤ E) (hs : 0 < s) (h1 : |f| ≤ C * B * E / s)
      (h2 : |e| ≤ C₁ * E / s) : |f - F / T * e| ≤ C₃ * B * E / s := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add h1 (mul_le_mul hF h2 (abs_nonneg _) (by positivity))).trans_eq ?_
    simp only [C₃]
    ring
  have hpow : 2 ^ 6 ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right two_pos (by omega)
  have key (s : ℝ) (hs : 0 < s) (hle : C₃ * B ≤ s) : |g y| ≤ ε / C₃ * s / 2 ^ n := by
    have h0 := hg (m + 3) (by omega) n (by omega) (fun x => s⁻¹ * g x) (fun x hx => ?_)
      (fun x k hx => ?_) (fun x hx => ?_) ?_ y hy hy'
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs] at h0
      exact h0.trans_eq (by ring)
    · have hx0 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
      have h1 := hadd zero_le_one hx0 (by rw [mul_one]; exact (hu U m hU x hx (by omega)).1)
        (by rw [mul_one]; exact (hc x (by omega)).1)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one_div]
      exact h1.trans (by rw [mul_one]; gcongr)
    · have hx0 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
      have h1 := hadd zero_le_one (by positivity : (0:ℝ) < (rad x : ℝ) ^ 2)
        (by rw [mul_one]; exact (hu U m hU x hx (by omega)).2.1 k)
        (by rw [mul_one]; exact (hc x (by omega)).2.1 k)
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one_div]
      refine le_trans (le_of_eq ?_) (h1.trans (by rw [mul_one]; gcongr))
      simp only [g]
      congr 1
      ring
    · have hx0 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
      have hsh := Radial.mem_shell_log (x := x) (mt Radial.rad_eq_zero.mpr (by omega))
      set l := Nat.log 2 (rad x)
      have hl : k₀ ≤ l := by
        have h1 := (Radial.mem_shell.mp hsh).2
        have h2 := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hx.trans_lt h1)
        omega
      have hE : √(excess (charge i j 1 ν) l) ≤ η := Real.sqrt_le_iff.mpr ⟨hη.le, hk₀ l hl⟩
      have h1 := hadd (Real.sqrt_nonneg _) (by positivity : (0:ℝ) < (rad x : ℝ) ^ 3)
        ((hu U m hU x hx (by omega)).2.2 l hsh) ((hc x (by omega)).2.2 l hsh)
      simp only [g]
      rw [lap_combine, abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, ← mul_div_assoc]
      exact h1.trans (by gcongr)
    · have h1 : (wave n).sum (fun x c => c * (s⁻¹ * g x)) =
          s⁻¹ * ((wave n).sum (fun x c => c * against i j ν U (unit x)) -
            F / T * (wave n).sum fun x c => c * charge i j 1 ν x) := by
        simp only [Finsupp.sum, mul_sum, ← sum_sub_distrib, g]
        exact sum_congr rfl fun x _ => by ring
      rw [h1, ← against_sum hU.continuous, ← two_sum_charge h]
      change s⁻¹ * (F - F / T * T) = 0
      rw [div_mul_cancel₀ _ hT0.ne', sub_self, mul_zero]
  have he : against i j ν U (unit y) - charge i j 1 ν y / T * F = g y := by
    simp only [g]
    ring
  rw [he]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  refine (key (C₃ * B + C₃ * 2 ^ n * δ / ε) (by positivity)
    (le_add_of_nonneg_right (by positivity))).trans_eq ?_
  field_simp

/-- The strong prediction from the lattice input. -/
theorem near_of_analytic (hA : Analytic) (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν)
    (hij : i ≠ j) (hq : Combine.Quadratic ν) : Far.Near i j ν := by
  intro a b ε ha hε
  obtain ⟨M, m₀, hM⟩ := sixfold_near hA hN h hij hq (a / 2) b (ε / 5) (half_pos ha) (by positivity)
  refine ⟨M, m₀, fun m hm n hn U hU y hy hy' => ?_⟩
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  obtain ⟨h1, h2⟩ := point_rad (Nat.two_pow_pos n) y
  push_cast at h1 h2
  refine (hM m hm n hn U hU y ?_ ?_).trans ?_
  · linarith [mul_le_mul_of_nonneg_right hy h2n.le]
  · exact h1.trans (mul_le_mul_of_nonneg_right hy' h2n.le)
  · refine div_le_div_of_nonneg_right ?_ h2n.le
    have h3 : √(sixfold ν U (2 ^ (m + 2))) ≤ 5 * √(2 ^ m * square ν U) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (sixfold_le_square h hU.continuous _).trans ?_⟩
      have h4 : 0 ≤ (2:ℝ) ^ m * square ν U := mul_nonneg (by positivity) (square_nonneg U)
      rw [mul_pow, Real.sq_sqrt h4]
      push_cast
      rw [pow_add]
      linarith
    calc ε / 5 * √(sixfold ν U (2 ^ (m + 2))) ≤ ε / 5 * (5 * √(2 ^ m * square ν U)) := by gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end

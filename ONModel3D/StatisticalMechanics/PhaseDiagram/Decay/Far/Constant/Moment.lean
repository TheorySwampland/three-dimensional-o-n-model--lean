module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Result

/-! The fourth moment of the reading of a Laplace window is at most the square of its
second one, by the row bound of the two parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window windowed two spread windowed_re window_add window_smul continuous_window)
open Ratio (wave bump abs_wave_le)
open Ratio.Far (wave_support)
open Settle (two_box exists_source two_source)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem half_box (s : Bool) (l : ℕ) : (half s l).support ⊆ box (2 ^ (l + 2)) := fun _ hx =>
  wave_support l (Finsupp.mem_support_iff.mpr (half_support (Finsupp.mem_support_iff.mp hx)))

theorem half_le (s : Bool) (l : ℕ) (x : Site) : half s l x ≤ 3 * curvature bump / 4 ^ l := by
  refine le_trans ?_ (abs_wave_le l x)
  rw [half_apply]
  refine max_le ?_ (abs_nonneg _)
  cases s
  exacts [neg_le_abs _, le_abs_self _]

/-- The pair of one part with itself is of the order of the radius. -/
theorem two_half (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : ∃ C : ℝ, 0 < C ∧ ∀ s l,
    0 ≤ two i j ν (half s l) (half s l) ∧ two i j ν (half s l) (half s l) ≤ C * 2 ^ l := by
  have hC := curvature_nonneg bump
  refine ⟨27 * (3 * curvature bump * 8 ^ 13) * (750000 * (3 * curvature bump) * 4 ^ 4) + 1,
    by positivity, fun s l => ⟨Duration.windowed_nonneg h hij (by simpa using half_nonneg s l)
      (by simpa using half_nonneg s l), ?_⟩⟩
  have hD : (0:ℝ) < 2 ^ l := by positivity
  by_cases h0 : half s l = 0
  · have h1 := two_source (i := i) (j := j) (ν := ν) 0 (half s l) 0
    rw [smul_zero, zero_mul] at h1
    rw [h0] at h1 ⊢
    rw [h1]; positivity
  have hr : 2 ^ (l + 2) ≤ 2 ^ (l + 13) / 1000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 2 ^ (l + 2) * 1000 ≤ 2 ^ (l + 2) * 2 ^ 11 := Nat.mul_le_mul_left _ (by norm_num)
      _ = _ := by rw [← pow_add]
  have hr' : 2 ^ (l + 13) / 1000 ≤ 2 ^ (l + 4) := by
    rw [show l + 13 = l + 4 + 9 by omega, pow_add 2 (l + 4)]
    omega
  obtain ⟨t, p, ht, htc, hp, he⟩ := exists_source (m := l + 13)
    (c := 3 * curvature bump * 8 ^ 13 * 2 ^ l) (half_nonneg s l)
    ((half_box s l).trans (Ratio.box_mono hr)) (fun x => (half_le s l x).trans_eq (by
      rw [pow_add, show (8:ℝ) ^ l = 2 ^ l * 4 ^ l by rw [← mul_pow]; norm_num]; field_simp)) h0
  have h2 := two_box h hij hp hr' (half_nonneg s l)
    ((half_box s l).trans (Ratio.box_mono (Nat.pow_le_pow_right two_pos (by omega)))) (half_le s l)
  nth_rewrite 1 [he]
  rw [two_source]
  refine (mul_le_mul htc h2.2 h2.1 (by positivity)).trans ?_
  have e : 750000 * (3 * curvature bump / 4 ^ l) * 4 ^ (l + 4) =
      750000 * (3 * curvature bump) * 4 ^ 4 := by rw [pow_add]; field_simp
  rw [e]
  nlinarith

theorem half_fourth (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : ∃ C : ℝ, 0 < C ∧ ∀ s l,
    ∫ σ, ‖window i j (half s l) σ‖ ^ 4 ∂ν.toMeasure ≤ C * 4 ^ l := by
  obtain ⟨C, hC, h1⟩ := two_half h hij
  refine ⟨2 * C ^ 2, by positivity, fun s l => ?_⟩
  have h2 := table_row h hij (half_nonneg s l) (P := {half s l, half s l}) (M := {half s l, half s l})
    (by simpa using half_nonneg s l) (by simpa using half_nonneg s l) rfl
  have h3 : windowed i j ν {half s l, half s l} {half s l, half s l} =
      ∫ σ, ‖window i j (half s l) σ‖ ^ 4 ∂ν.toMeasure := by
    rw [windowed_re]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h4 := Complex.mul_conj (window i j (half s l) σ)
    have h5 : spread i j {half s l, half s l} {half s l, half s l} σ =
        ((‖window i j (half s l) σ‖ ^ 4 : ℝ) : ℂ) := by
      simp only [spread, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
      rw [mul_mul_mul_comm, h4, Complex.normSq_eq_norm_sq]
      push_cast; ring
    dsimp only
    rw [h5, Complex.ofReal_re]
  rw [← h3]
  refine h2.trans ?_
  obtain ⟨g1, g2⟩ := h1 s l
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, Multiset.card_cons, Multiset.card_singleton, Nat.factorial]
  have h6 := mul_le_mul g2 g2 g1 (by positivity)
  have e : C * 2 ^ l * (C * 2 ^ l) = C ^ 2 * 4 ^ l := by
    rw [show (4:ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]; ring
  rw [e] at h6
  push_cast
  linarith

/-- One component of the reading of a window. -/
def comp (w : Window) (k : Fin N) (σ : SpinConfiguration N) : ℝ := w.sum fun x a => a * (σ x).val k

theorem comp_re (w : Window) (k l : Fin N) (σ : SpinConfiguration N) :
    comp w k σ = (window k l w σ).re := by
  rw [comp, window, Finsupp.sum, Finsupp.sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_ofReal_mul, coord]
  simp

theorem continuous_comp (w : Window) (k : Fin N) : Continuous (comp w k) := by
  have h : comp w k = fun σ => (window k k w σ).re := funext fun σ => comp_re w k k σ
  rw [h]
  exact Complex.continuous_re.comp (continuous_window k k w)

/-- The fourth moment of a component of a Laplace window. -/
theorem comp_fourth (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : ∃ C : ℝ, 0 < C ∧ ∀ l,
    ∫ σ, comp (wave l) i σ ^ 4 ∂ν.toMeasure ≤ C * 4 ^ l := by
  obtain ⟨C, hC, h1⟩ := half_fourth h hij
  refine ⟨16 * C, by positivity, fun l => ?_⟩
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc (s : Bool) : Integrable (fun σ => ‖window i j (half s l) σ‖ ^ 4) ν.toMeasure :=
    hi (((continuous_window i j (half s l)).norm).pow 4)
  have h2 (σ : SpinConfiguration N) : comp (wave l) i σ ^ 4 ≤
      8 * (‖window i j (half true l) σ‖ ^ 4 + ‖window i j (half false l) σ‖ ^ 4) := by
    have e : wave l = half true l + (-1 : ℝ) • half false l := by rw [wave_half]; module
    have h3 : |comp (wave l) i σ| ≤ ‖window i j (half true l) σ‖ + ‖window i j (half false l) σ‖ := by
      rw [comp_re _ i j, e, window_add, window_smul]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans_eq ?_)
      rw [norm_mul]; simp
    set x := ‖window i j (half true l) σ‖
    set y := ‖window i j (half false l) σ‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 4
    rw [show |comp (wave l) i σ| ^ 4 = comp (wave l) i σ ^ 4 from Even.pow_abs (by decide) _] at h4
    refine h4.trans ?_
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg hx hy,
      mul_nonneg (mul_nonneg hx hy) (sq_nonneg (x - y)), sq_nonneg (x + y)]
  refine (integral_mono (hi ((continuous_comp _ _).pow 4)) (((hc true).add (hc false)).const_mul 8)
    h2).trans ?_
  rw [integral_const_mul]
  rw [integral_add' (hc true) (hc false)]
  linarith [h1 true l, h1 false l]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Model
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The single steps are moderate against a source near the origin,
non-gaussianity/summable/interval.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window window windowed two spread)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open QuantumFieldTheory.SpinField.OrderedPhase.Flat (curvature curvature_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The Laplacian of the cutoff vanishes well inside the plateau. -/
theorem lap_zero {l : ℕ} (hl : 4 ≤ l) {x : Site} (hx : ‖x‖ ≤ (2:ℝ) ^ l / 2) :
    Radial.lap (fun y => Radial.cutoff (2 ^ l) y / 2) x = 0 := by
  have h16 : (16:ℝ) ≤ 2 ^ l := by
    calc (16:ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hl
  have hc (y : Site) (hy : ‖y‖ ≤ (2:ℝ) ^ l / 2 + 1) : Radial.cutoff (2 ^ l) y = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have hs : Radial.square y ≤ 3 * ((2:ℝ) ^ l / 2 + 1) ^ 2 := by
      refine (sum_le_sum (g := fun _ => ((2:ℝ) ^ l / 2 + 1) ^ 2) fun k _ => ?_).trans (by simp)
      have := (norm_le_pi_norm y k).trans hy
      rw [Int.norm_eq_abs] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h1 : Radial.square y / ((2:ℝ) ^ l) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hstep (k : Fin 3) : ‖Infrared.step k‖ ≤ 1 := by simp [Infrared.step, Pi.norm_single]
  rw [Radial.lap]
  refine sum_eq_zero fun k _ => ?_
  rw [hc x (by linarith), hc (x + _) ((norm_add_le _ _).trans (by linarith [hstep k])),
    hc (x - _) ((norm_sub_le _ _).trans (by linarith [hstep k]))]
  ring

theorem step_apply (l : ℕ) (x : Site) : step l x = wave (l + 1) x - wave l x := rfl

theorem step_support (l : ℕ) : (step l).support ⊆ box (2 ^ (l + 3)) := by
  intro x hx
  by_contra hb
  rw [Finsupp.mem_support_iff, step_apply, wave_apply, wave_apply, ite_eq_right hb,
    ite_eq_right fun h => hb (box_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) h)] at hx
  simp at hx

theorem abs_step_le (l : ℕ) (x : Site) : |step l x| ≤ 6 * curvature bump / 4 ^ l := by
  have h1 := abs_wave_le (l + 1) x
  have h2 := abs_wave_le l x
  have h3 : 3 * curvature bump / 4 ^ (l + 1) ≤ 3 * curvature bump / 4 ^ l :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (curvature_nonneg _)) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [step_apply]
  refine (abs_sub _ _).trans ?_
  have h4 : 6 * curvature bump / (4:ℝ) ^ l = 3 * curvature bump / 4 ^ l +
    3 * curvature bump / 4 ^ l := by ring
  linarith

/-- The total weight of a step is of the order of its radius. -/
theorem step_total (l : ℕ) :
    (step l).sum (fun _ a => |a|) ≤ 11000 * curvature bump * 2 ^ (l + 3) := by
  have hK := curvature_nonneg bump
  calc _ ≤ ∑ x ∈ box (2 ^ (l + 3)), |step l x| :=
        sum_le_sum_of_subset_of_nonneg (step_support l) fun _ _ _ => abs_nonneg _
    _ ≤ ((box (2 ^ (l + 3))).card : ℝ) * (6 * curvature bump / 4 ^ l) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun x _ => abs_step_le l x
    _ ≤ (3 * 2 ^ (l + 3)) ^ 3 * (6 * curvature bump / 4 ^ l) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Pressure.box_card]
        push_cast
        have : (1:ℝ) ≤ 2 ^ (l + 3) := one_le_pow₀ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 10368 * curvature bump * 2 ^ (l + 3) := by
        have : (4:ℝ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
        rw [this, pow_add]
        field_simp
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith

/-- The two-point function of two windows as a double sum. -/
theorem two_sum (ht : IsTranslationInvariant ν) (p f : Window) :
    two i j ν p f = ∑ x ∈ p.support, ∑ y ∈ f.support, p x * f y * charge i j 1 ν (y - x) := by
  have hc (x y : Site) : Continuous fun σ : SpinConfiguration N =>
      (p x : ℂ) * coord i j (σ x) * ((f y : ℂ) * conj (coord i j (σ y))) :=
    (continuous_const.mul (Growth.continuous_site i j x)).mul
      (continuous_const.mul (Complex.continuous_conj.comp (Growth.continuous_site i j y)))
  have he : second i j ν p f = ∑ x ∈ p.support, ∑ y ∈ f.support,
      ∫ σ, (p x : ℂ) * coord i j (σ x) * ((f y : ℂ) * conj (coord i j (σ y))) ∂ν.toMeasure := by
    rw [second]
    simp only [window, Finsupp.sum, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable (continuous_finsetSum _ fun y _ => hc x y)]
    exact sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => integrable (hc x y)
  rw [two_eq, he, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  have h1 : (∫ σ, (p x : ℂ) * coord i j (σ x) * ((f y : ℂ) * conj (coord i j (σ y)))
      ∂ν.toMeasure) = ((p x * f y : ℝ) : ℂ) *
        ∫ σ, Growth.labels i j {x} {y} σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by simp [Growth.labels]; ring)
  rw [h1, Complex.re_ofReal_mul]
  exact congrArg _ (Growth.table_pair ht x y)

/-- A bound of the response by the total weight. -/
theorem two_le (ht : IsTranslationInvariant ν) {p f : Window} (hp : 0 ≤ p)
    (h1 : p.sum (fun _ a => a) = 1) (hf : 0 ≤ f) {B : ℝ}
    (hB : ∀ x ∈ p.support, ∀ y ∈ f.support, charge i j 1 ν (y - x) ≤ B) :
    two i j ν p f ≤ B * f.sum fun _ a => a := by
  rw [two_sum ht]
  calc _ ≤ ∑ x ∈ p.support, ∑ y ∈ f.support, p x * f y * B :=
        sum_le_sum fun x hx => sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hB x hx y hy) (mul_nonneg (hp x) (hf y))
    _ = (p.sum fun _ a => a) * (B * f.sum fun _ a => a) := by
        rw [Finsupp.sum, Finsupp.sum, mul_sum, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h1, one_mul]

/-- The elementary input of the triangle page. -/
theorem moderate (h : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j) :
    Moderate i j ν := by
  have hK := curvature_nonneg bump
  refine ⟨264000000 * curvature bump, fun p a l hS hal => ⟨step_support l, ?_, ?_⟩⟩
  · refine (step_total l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  · have hB : ∀ x ∈ p.support, ∀ y ∈ ((step l).mapRange (fun a => |a|) abs_zero).support,
        charge i j 1 ν (y - x) ≤ 3000 / 2 ^ l := by
      intro x hx y hy
      rcases lt_or_ge l 4 with hl | hl
      · refine ((le_abs_self _).trans (Growth.abs_charge_le_one hij h.stationary 1 _)).trans ?_
        rw [le_div_iff₀ (by positivity), one_mul]
        calc (2:ℝ) ^ l ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hl.le
          _ ≤ _ := by norm_num
      · have hy1 : (2:ℝ) ^ l / 2 < ‖y‖ := by
          by_contra hle
          rw [not_lt] at hle
          rw [Finsupp.mem_support_iff, Finsupp.mapRange_apply, step_apply, wave_apply, wave_apply,
            lap_zero hl hle, lap_zero (by omega) (hle.trans (div_le_div_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)))] at hy
          simp at hy
        have hx1 : ‖x‖ ≤ (2:ℝ) ^ l / 1000 := by
          refine (mem_box_norm.mp (hS.support hx)).trans ?_
          refine (Nat.cast_div_le (α := ℝ)).trans ?_
          push_cast
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hal) (by norm_num)
        have hd : (2:ℝ) ^ l / 4 ≤ dist (y - x) 0 := by
          rw [dist_zero_right]
          have := norm_sub_norm_le y x
          have h2 : (0:ℝ) < 2 ^ l := by positivity
          linarith
        rw [Growth.charge_one h.stationary h.isotropic]
        have hN' : (2:ℝ) / N ≤ 1 := by
          rw [div_le_one (by exact_mod_cast N.pos)]
          exact_mod_cast hN
        obtain ⟨h0, h1⟩ := h.point (y - x)
        calc _ ≤ 1 * (375 / (1 + dist (y - x) 0)) := mul_le_mul hN' h1 h0 zero_le_one
          _ ≤ 375 / ((2:ℝ) ^ l / 4) := by
              rw [one_mul]
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ ≤ _ := by
              rw [div_div_eq_mul_div]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hs : ((step l).mapRange (fun a => |a|) abs_zero).sum (fun _ a => a) =
        (step l).sum fun _ a => |a| := Finsupp.sum_mapRange_index fun _ => rfl
    refine (two_le h.stationary hS.nonneg hS.total (fun x => abs_nonneg _) hB).trans ?_
    rw [hs]
    calc _ ≤ 3000 / 2 ^ l * (11000 * curvature bump * 2 ^ (l + 3)) :=
          mul_le_mul_of_nonneg_left (step_total l) (by positivity)
      _ = _ := by rw [pow_add]; field_simp; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end

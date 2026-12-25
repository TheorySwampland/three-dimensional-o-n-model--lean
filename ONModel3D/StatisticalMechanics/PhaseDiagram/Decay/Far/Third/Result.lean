module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Size

/-! The third moment of the normalized double label under the two parts of a far Laplace
window, arrival/remote.md (3), in the units of the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window)
open Ratio (relative wave wave_apply)
open Ratio.Far (seed seed_nonneg seed_le wave_mass)
open Tensor (point)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem cube_identity (a w : ℂ) : a.re ^ 3 * w.re = (a ^ 3 * w).re / 8 + (a ^ 3 * conj w).re / 8 +
    3 / 8 * (a ^ 2 * conj a * w).re + 3 / 8 * (a * conj a ^ 2 * w).re := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The third moment reads the neutral word. -/
theorem third_eq (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ) (v : Site → ℝ)
    (f g : Window) : ∫ σ, twin i j (box R) v σ ^ 3 * far i j f g σ ∂ν.toMeasure =
      3 / 8 * cubic i j ν R v f g := by
  set a := fun σ : SpinConfiguration N => pole i j (box R) v σ
  set w := fun σ : SpinConfiguration N => window i j f σ * window i j g σ
  have ca : Continuous a := continuous_pole _ _
  have cw : Continuous w := (Ratio.continuous_window i j f).mul (Ratio.continuous_window i j g)
  have cā : Continuous fun σ => conj (a σ) := Complex.continuous_conj.comp ca
  have cw' : Continuous fun σ => conj (w σ) := Complex.continuous_conj.comp cw
  have ta (s : ℝ) (σ) : a (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) ^ 2 * a σ :=
    pole_turn hij _ _ s σ
  have tw (s : ℝ) (σ) : w (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) ^ 2 * w σ := by
    have h1 (f : Window) : window i j f (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) * window i j f σ :=
      Ratio.window_rotate hij s f σ
    simp only [w, h1]; ring
  have unit (s : ℝ) : Complex.exp (↑(-s) * Complex.I) * conj (Complex.exp (↑(-s) * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have zero {F : SpinConfiguration N → ℂ} (hF : Continuous F) {n : ℕ} (hn : n ≠ 0)
      (hc : ∀ (s : ℝ) σ, F (turn hij s σ) = Complex.exp (↑(-s) * Complex.I) ^ n * F σ) :
      ∫ σ, (F σ).re ∂ν.toMeasure = 0 := by
    rw [← Ratio.re_integral hF, mean_charge h hij hF (n := n) (by exact_mod_cast hn)
      fun s σ => by rw [zpow_natCast]; exact hc s σ]
    rfl
  have z1 := zero (F := fun σ => a σ ^ 3 * w σ) ((ca.pow 3).mul cw) (n := 8) (by norm_num)
    fun s σ => by simp only [ta, tw]; ring
  have z2 := zero (F := fun σ => a σ ^ 3 * conj (w σ)) ((ca.pow 3).mul cw') (n := 4) (by norm_num)
    fun s σ => by
      simp only [ta, tw, map_mul, map_pow]
      linear_combination (Complex.exp (↑(-s) * Complex.I) ^ 4 * a σ ^ 3 * conj (w σ)) *
        (Complex.exp (↑(-s) * Complex.I) * conj (Complex.exp (↑(-s) * Complex.I)) + 1) * unit s
  have z3 := zero (F := fun σ => a σ ^ 2 * conj (a σ) * w σ) (((ca.pow 2).mul cā).mul cw) (n := 4)
    (by norm_num) fun s σ => by
      simp only [ta, tw, map_mul, map_pow]
      linear_combination (Complex.exp (↑(-s) * Complex.I) ^ 4 * a σ ^ 2 * conj (a σ) * w σ) *
        (Complex.exp (↑(-s) * Complex.I) * conj (Complex.exp (↑(-s) * Complex.I)) + 1) * unit s
  have hi {F : SpinConfiguration N → ℂ} (hF : Continuous F) : Integrable (fun σ => (F σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have i1 : Integrable (fun σ => (a σ ^ 3 * w σ).re / 8) ν.toMeasure :=
    (hi (F := fun σ => a σ ^ 3 * w σ) ((ca.pow 3).mul cw)).div_const 8
  have i2 : Integrable (fun σ => (a σ ^ 3 * conj (w σ)).re / 8) ν.toMeasure :=
    (hi (F := fun σ => a σ ^ 3 * conj (w σ)) ((ca.pow 3).mul cw')).div_const 8
  have i3 : Integrable (fun σ => 3 / 8 * (a σ ^ 2 * conj (a σ) * w σ).re) ν.toMeasure :=
    (hi (F := fun σ => a σ ^ 2 * conj (a σ) * w σ) (((ca.pow 2).mul cā).mul cw)).const_mul (3 / 8)
  have i4 : Integrable (fun σ => 3 / 8 * (a σ * conj (a σ) ^ 2 * w σ).re) ν.toMeasure :=
    (hi (F := fun σ => a σ * conj (a σ) ^ 2 * w σ) ((ca.mul (cā.pow 2)).mul cw)).const_mul (3 / 8)
  have i12 : Integrable (fun σ => (a σ ^ 3 * w σ).re / 8 + (a σ ^ 3 * conj (w σ)).re / 8) ν.toMeasure :=
    i1.add i2
  have i13 : Integrable (fun σ => (a σ ^ 3 * w σ).re / 8 + (a σ ^ 3 * conj (w σ)).re / 8 +
      3 / 8 * (a σ ^ 2 * conj (a σ) * w σ).re) ν.toMeasure := i12.add i3
  have he (σ) : twin i j (box R) v σ ^ 3 * far i j f g σ = (a σ ^ 3 * w σ).re / 8 +
      (a σ ^ 3 * conj (w σ)).re / 8 + 3 / 8 * (a σ ^ 2 * conj (a σ) * w σ).re +
        3 / 8 * (a σ * conj (a σ) ^ 2 * w σ).re := by
    rw [twin_eq]; exact cube_identity _ _
  simp only [he]
  rw [integral_add i13 i4, integral_add i12 i3, integral_add i1 i2,
    integral_div, integral_div, integral_const_mul, integral_const_mul, z1, z2, z3, ← cubic_integral]
  ring

/-- The positive part of a Laplace window for `true`, the negative one for `false`. -/
def half (s : Bool) (n : ℕ) : Window :=
  (wave n).mapRange (fun a => max (bif s then a else -a) 0) (by cases s <;> simp)

theorem half_apply (s : Bool) (n : ℕ) (x : Site) :
    half s n x = max (bif s then wave n x else -wave n x) 0 := rfl

theorem half_nonneg (s : Bool) (n : ℕ) : 0 ≤ half s n := fun _ => le_max_right _ _

theorem wave_half (n : ℕ) : wave n = half true n - half false n := by
  ext x
  rw [Finsupp.sub_apply, half_apply, half_apply, Bool.cond_true, Bool.cond_false]
  rcases le_total 0 (wave n x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem half_support {s : Bool} {n : ℕ} {x : Site} (h : half s n x ≠ 0) : wave n x ≠ 0 := by
  intro h0
  refine h ?_
  rw [half_apply, h0]
  cases s <;> simp

/-- The parts of a late Laplace window live in one shell. -/
theorem half_shell {s : Bool} {n : ℕ} (hn : 4 ≤ n) {x : Site} (h : half s n x ≠ 0) :
    1 / 2 ≤ ‖point (2 ^ n) x‖ ∧ ‖point (2 ^ n) x‖ ≤ 8 := by
  have hx := half_support h
  have hS : (0:ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  constructor
  · by_contra hlt
    refine hx ?_
    have h1 : ‖x‖ ≤ (2:ℝ) ^ n / 2 := by
      have h2 := Tensor.radius_le_norm (r := 2 ^ n) (by positivity) x
      rw [Growth.radius_cast] at h2
      push_cast at h2
      nlinarith [not_le.mp hlt, (by positivity : (0:ℝ) < 2 ^ n)]
    rw [wave_apply, Ratio.lap_zero hn h1, ite_self]
  · have hb : x ∈ box (2 ^ (n + 2)) := by
      by_contra hb
      exact hx (by rw [wave_apply, ite_eq_right hb])
    refine (norm_point_le (by positivity) hb).trans (le_of_eq ?_)
    push_cast; rw [pow_add]; field_simp; norm_num

theorem half_total : ∃ K : ℝ, 0 < K ∧ ∀ s n, total (half s n) ≤ K * 2 ^ n := by
  obtain ⟨K, hK, h⟩ := wave_mass
  refine ⟨K, hK, fun s n => ?_⟩
  refine le_trans ?_ (h n)
  have hsub : (half s n).support ⊆ box (2 ^ (n + 2)) := fun x hx => by
    by_contra hb
    exact half_support (Finsupp.mem_support_iff.mp hx) (by rw [wave_apply, ite_eq_right hb])
  refine (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => half_nonneg s n x).trans
    (sum_le_sum fun x _ => ?_)
  rw [half_apply]
  refine max_le ?_ (abs_nonneg _)
  cases s
  · exact neg_le_abs _
  · exact le_abs_self _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end

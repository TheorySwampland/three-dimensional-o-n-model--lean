module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Single
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Exponential

/-! Integrate the pendants. A small field on the pendants is at most a field on the
lattice spins, and the easy plane on the pendants is at least an easy plane on the lattice
spins, moderate.md, section 6, items 1 and 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory LeeYang PhaseDiagram PhaseDiagram.Threshold
open Anisotropy (weigh attach integral_attach continuous_value abs_value_le integrable_factor
  continuous_planar continuous_weigh)
open scoped InnerProductSpace

variable {N : ℕ+}

/-- The weight of a lattice spin whose pendant carries no term. -/
def base (N : ℕ+) : ℝ := part N.val 1

/-- The ratio of the magnetization of a pendant to that of its lattice spin. -/
def pullRatio (N : ℕ+) : ℝ := part (N.val + 2) 1 / (N.val * base N)

/-- The ratio of the planar excess of a pendant to that of its lattice spin. -/
def planeRatio (N : ℕ+) : ℝ := part (N.val + 4) 1 / ((N.val + 2) * (N.val * base N))

theorem size_pos (N : ℕ+) : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.pos

theorem base_pos (N : ℕ+) : 0 < base N := part_pos N.pos zero_le_one

theorem planeRatio_pos (N : ℕ+) : 0 < planeRatio N := by
  have := size_pos N
  have := base_pos N
  have := part_pos (n := N.val + 4) (by omega) zero_le_one
  unfold planeRatio
  positivity

theorem coordinate_eq (c : Fin N) (t : Spin N) :
    t.val c = ⟪t.val, EuclideanSpace.single c (1 : ℝ)⟫_ℝ := by
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp

theorem integrable_site (u : Spin N) {f : Spin N → ℝ} (hf : Continuous f) :
    Integrable (fun t => f t * Real.exp ⟪u.val, t.val⟫_ℝ) (sphereLaw N) := by
  simpa only [add_zero] using integrable_factor (ψ := fun _ => 0) continuous_const u hf

theorem integrable_weigh {ψ : Spin N → ℝ} (hψ : Continuous ψ) (u : Spin N) :
    Integrable (fun t => Real.exp (⟪u.val, t.val⟫_ℝ + ψ t)) (sphereLaw N) := by
  simpa only [one_mul] using integrable_factor hψ u (f := fun _ => 1) continuous_const

theorem integral_base (u : Spin N) :
    ∫ t, Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N = base N := by
  have h := integral_partition (N := N) u.val
  rw [norm_eq_of_mem_sphere, one_pow] at h
  refine Eq.trans ?_ h
  simp only [real_inner_comm]

theorem integral_first (c : Fin N) (u : Spin N) :
    ∫ t : Spin N, t.val c * Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N =
      base N * (pullRatio N * u.val c) := by
  have h := integral_field (N := N) u.val (EuclideanSpace.single c (1 : ℝ))
  rw [norm_eq_of_mem_sphere, one_pow] at h
  simp only [← coordinate_eq] at h
  have hN := (size_pos N).ne'
  have hb := (base_pos N).ne'
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [real_inner_comm]
  · rw [pullRatio]
    field_simp

theorem integral_second (c : Fin N) (u : Spin N) :
    ∫ t : Spin N, t.val c ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N =
      base N * (1 / N.val + planeRatio N * (u.val c ^ 2 - 1 / N.val)) := by
  have h := integral_inner_sq (N := N) (norm_eq_of_mem_sphere u)
    (v := EuclideanSpace.single c (1 : ℝ)) (by simp)
  simp only [← coordinate_eq] at h
  have hN := (size_pos N).ne'
  have hb := (base_pos N).ne'
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [real_inner_comm]
  · have hs := part_step N.pos 1
    rw [one_mul, ← sub_eq_iff_eq_add] at hs
    rw [← hs, planeRatio]
    change (base N - _ + _) / _ = _
    have h2 : (N.val : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem pullRatio_nonneg (N : ℕ+) : 0 ≤ pullRatio N := by
  have := size_pos N
  have := base_pos N
  have := part_pos (n := N.val + 2) (by omega) zero_le_one
  unfold pullRatio
  positivity

theorem pullRatio_le_one (N : ℕ+) : pullRatio N ≤ 1 := by
  let e : Spin N := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := integral_first 0 e
  have h2 : ∫ t : Spin N, t.val 0 * Real.exp ⟪e.val, t.val⟫_ℝ ∂sphereLaw N ≤ base N := by
    rw [← integral_base e]
    refine integral_mono (integrable_site e (continuous_value 0))
      (by simpa only [one_mul] using integrable_site e (f := fun _ => 1) continuous_const)
        fun t => ?_
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((le_abs_self _).trans (abs_value_le 0 t))
  rw [h1, show e.val 0 = 1 by simp [e], mul_one] at h2
  exact le_of_mul_le_mul_left (h2.trans_eq (mul_one _).symm) (base_pos N)

theorem weigh_field_le (a : Fin N) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u : Spin N) :
    weigh (fun t => h * t.val a) u ≤ base N * Real.exp (h * pullRatio N * u.val a + h ^ 2) := by
  have hf : Continuous fun t : Spin N => 1 + h * t.val a + h ^ 2 :=
    (continuous_const.add ((continuous_value a).const_mul h)).add continuous_const
  have h2 : weigh (fun t => h * t.val a) u ≤
      ∫ t : Spin N, (1 + h * t.val a + h ^ 2) * Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N := by
    refine integral_mono (integrable_weigh ((continuous_value a).const_mul h) u)
      (integrable_site u hf) fun t => ?_
    have h3 : |h * t.val a| ≤ h := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (abs_value_le a t)
    have h4 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h3.trans h1))).2
    have h5 : (h * t.val a) ^ 2 ≤ h ^ 2 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
    dsimp only
    rw [Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine h2.trans ?_
  have h6 : ∫ t : Spin N, (1 + h * t.val a + h ^ 2) * Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N =
      base N * (h * pullRatio N * u.val a + h ^ 2 + 1) := by
    have he (t : Spin N) : (1 + h * t.val a + h ^ 2) * Real.exp ⟪u.val, t.val⟫_ℝ =
        (1 + h ^ 2) * Real.exp ⟪u.val, t.val⟫_ℝ + h * (t.val a * Real.exp ⟪u.val, t.val⟫_ℝ) := by
      ring
    simp only [he]
    rw [integral_add (integrable_site u continuous_const)
      ((integrable_site u (continuous_value a)).const_mul h), integral_const_mul,
        integral_const_mul, integral_base, integral_first]
    ring
  rw [h6]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (base_pos N).le

theorem weigh_plane_ge (a b : Fin N) (s : ℝ) (u : Spin N) :
    base N * Real.exp (s * (2 / N.val) + s * planeRatio N * (planar a b u - 2 / N.val)) ≤
      weigh (fun t => s * planar a b t) u := by
  let m := s * (2 / N.val) + s * planeRatio N * (planar a b u - 2 / N.val)
  have hp := continuous_planar a b (N := N)
  have hf : Continuous fun t : Spin N => Real.exp m * (1 - m + s * planar a b t) :=
    continuous_const.mul (continuous_const.add (hp.const_mul s))
  have h2 : ∫ t : Spin N, Real.exp m * (1 - m + s * planar a b t) *
      Real.exp ⟪u.val, t.val⟫_ℝ ∂sphereLaw N ≤ weigh (fun t => s * planar a b t) u := by
    refine integral_mono (integrable_site u hf) (integrable_weigh (hp.const_mul s) u)
      fun t => ?_
    have h3 := Real.add_one_le_exp (s * planar a b t - m)
    have h4 : Real.exp (s * planar a b t) = Real.exp m * Real.exp (s * planar a b t - m) := by
      rw [← Real.exp_add]
      ring_nf
    dsimp only
    rw [Real.exp_add ⟪u.val, t.val⟫_ℝ, mul_comm (Real.exp ⟪u.val, t.val⟫_ℝ), h4]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      (Real.exp_pos _).le
    linarith
  refine le_trans (le_of_eq ?_) h2
  have he (t : Spin N) : Real.exp m * (1 - m + s * planar a b t) * Real.exp ⟪u.val, t.val⟫_ℝ =
      Real.exp m * (1 - m) * Real.exp ⟪u.val, t.val⟫_ℝ + Real.exp m * s *
        (t.val a ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ + t.val b ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ) := by
    rw [planar]
    ring
  have hq (c : Fin N) : Integrable (fun t : Spin N => t.val c ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ)
      (sphereLaw N) := integrable_site u ((continuous_value c).pow 2)
  have hab : Integrable (fun t : Spin N => t.val a ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ +
      t.val b ^ 2 * Real.exp ⟪u.val, t.val⟫_ℝ) (sphereLaw N) := (hq a).add (hq b)
  simp only [he]
  rw [integral_add (integrable_site u continuous_const) (hab.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (hq a) (hq b), integral_base,
    integral_second, integral_second]
  change base N * Real.exp m = _
  simp only [m, planar]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end

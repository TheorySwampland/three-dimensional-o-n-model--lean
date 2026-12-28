module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Law

/-!
# The tilted covariance as a sum over pairs of sites

The covariance of two planar fields is a sum over pairs of spin
components. For every pair of sites outside the observed set, the
average over the observed spins is bounded by the ordinary paths which
avoid the set, uniformly in both field strengths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Set
open StatisticalMechanics.LeeYang (prior)
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (vacuum vacuum_pos response)
open NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Chain (variance)
open NonGaussian.Bridge.Chain.Lattice (variance_window)
open scoped Topology ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (h k : I → Fin 2 → ℝ)

/-- Both fields with their strengths. -/
def mixture (u v : ℝ) (i : I) (c : Fin 2) : ℝ := u * h i c + v * k i c

omit [DecidableEq I] in
theorem mixture_plane (u v : ℝ) (σ : I → Spin 2) :
    field (mixture h k u v) 1 σ = u * plane h σ + v * plane k σ := by
  rw [field_one]
  simp only [plane, mixture, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem tilted_moment (F : (I → Spin 2) → ℝ) (ξ : I → Spin 2) (u v : ℝ) :
    (tilted g S (mixture h k u v) ξ).moment (fun η => F (splice S η ξ)) =
      unit (mixture h k u v) * reading g S h k F ξ u v := by
  rw [reading, fixedMoment, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  change F (splice S η ξ) * (density g 1 (splice S η ξ) *
    (reader I).likelihood (report (mixture h k u v)) 1 (splice S η ξ)) = _
  rw [likelihood_eq, mixture_plane]
  ring

theorem tilted_one (ξ : I → Spin 2) (u v : ℝ) :
    (tilted g S (mixture h k u v) ξ).mass 1 =
      unit (mixture h k u v) * reading g S h k (fun _ => 1) ξ u v := by
  rw [← tilted_moment]
  exact integral_congr_ae (.of_forall fun η => (one_mul _).symm)

/-- The contribution of one pair of components. -/
def cell (p q : I × Fin 2) (ξ : I → Spin 2) (u v : ℝ) : ℝ :=
  reading g S h k (fun σ => coord p.2 p.1 σ * coord q.2 q.1 σ) ξ u v -
    reading g S h k (coord p.2 p.1) ξ u v / reading g S h k (fun _ => 1) ξ u v *
      reading g S h k (coord q.2 q.1) ξ u v

theorem cell_eq {p q : I × Fin 2} (hp : p.1 ∉ S) (hq : q.1 ∉ S) (ξ : I → Spin 2) (u v : ℝ) :
    unit (mixture h k u v) * cell g S h k p q ξ u v =
      (tilted g S (mixture h k u v) ξ).covariance p.2 q.2 p.1 q.1 := by
  have hc {p : I × Fin 2} (hp : p.1 ∉ S) :
      coord p.2 p.1 = fun η => coord p.2 p.1 (splice S η ξ) := by
    funext η
    simp [coord, splice, hp]
  have hu := (unit_pos (mixture h k u v)).ne'
  have hr := (reading_pos g S h k ξ u v).ne'
  have e₁ := tilted_moment g S h k (coord p.2 p.1) ξ u v
  have e₂ := tilted_moment g S h k (coord q.2 q.1) ξ u v
  have e₃ := tilted_moment g S h k (fun σ => coord p.2 p.1 σ * coord q.2 q.1 σ) ξ u v
  rw [← hc hp] at e₁
  rw [← hc hq] at e₂
  have e₄ : (fun η => coord p.2 p.1 (splice S η ξ) * coord q.2 q.1 (splice S η ξ)) =
      fun η => coord p.2 p.1 η * coord q.2 q.1 η := by
    funext η
    rw [← congrFun (hc hp) η, ← congrFun (hc hq) η]
  rw [e₄] at e₃
  rw [Planar.Scaling.Equator.Window.Bridge.Tilt.covariance, e₁, e₂, e₃, tilted_one, cell]
  field_simp

theorem cell_cont (p q : I × Fin 2) :
    Continuous fun z : (I → Spin 2) × ℝ × ℝ => cell g S h k p q z.1 z.2.1 z.2.2 :=
  (reading_cont g S h k ((coord_cont _ _).mul (coord_cont _ _))).sub
    (((reading_cont g S h k (coord_cont _ _)).div (reading_cont g S h k continuous_const)
      fun z => (reading_pos g S h k z.1 z.2.1 z.2.2).ne').mul
        (reading_cont g S h k (coord_cont _ _)))

theorem misses_ne_top (a b : I) : misses g S a b ≠ ∞ :=
  ((le_add_self.trans (through_add g S a b).le).trans_lt ENNReal.ofReal_lt_top).ne

theorem cell_average {p q : I × Fin 2} (hp : p.1 ∉ S) (hq : q.1 ∉ S) (u v : ℝ) :
    (∫ ξ, |cell g S h k p q ξ u v| ∂prior I 2) ≤
      growth g (mixture h k u v) / 2 * vacuum g 1 * (misses g S p.1 q.1).toReal := by
  let U := unit (mixture h k u v)
  have hU : 0 < U := unit_pos _
  have hG := growth_pos g (mixture h k u v)
  have hV := vacuum_pos g 1
  have hc : Continuous fun ξ => |2 * (U * cell g S h k p q ξ u v)| :=
    (continuous_const.mul (continuous_const.mul ((cell_cont g S h k p q).comp
      (by fun_prop : Continuous fun ξ : I → Spin 2 => (ξ, u, v))))).abs
  have ht := tilted_covariance g S (mixture h k u v) p.2 q.2 hp hq
  simp only [← cell_eq g S h k hp hq] at ht
  change (∫⁻ ξ, ENNReal.ofReal |2 * (U * cell g S h k p q ξ u v)| ∂prior I 2) ≤ _ at ht
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun _ => abs_nonneg _),
    ← ENNReal.ofReal_toReal (misses_ne_top g S p.1 q.1),
    ← ENNReal.ofReal_mul (by positivity)] at ht
  have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ht
  have he : (∫ ξ, |2 * (U * cell g S h k p q ξ u v)| ∂prior I 2) =
      2 * U * ∫ ξ, |cell g S h k p q ξ u v| ∂prior I 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [abs_mul, abs_mul, abs_of_pos hU, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_assoc]
  rw [he] at hr
  refine le_of_mul_le_mul_left (hr.trans (le_of_eq ?_)) (by positivity : 0 < 2 * U)
  change U * _ * _ * _ = _
  ring

omit [Fintype I] [DecidableEq I] in
theorem size_mixture {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    size (mixture h k u v) ≤ size h + size k := by
  intro i
  simp only [size, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  · rw [abs_mul, abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2

/-- A growth factor for all field strengths. -/
def top : ℝ := 2 * Real.exp (4 * variance g (size h + size k) 1)

omit [DecidableEq I] in
theorem growth_le {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    growth g (mixture h k u v) ≤ top g h k := by
  have hw := variance_window g (size_nonneg _) (size_mixture h k hu hv) 1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end

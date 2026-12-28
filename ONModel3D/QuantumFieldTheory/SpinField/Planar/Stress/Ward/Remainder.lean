module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Affine

/-! The first omitted term in the velocity expansion. The derivative of a dyadic
cutoff costs one inverse width. A local stress bound of order width⁻³⁻Δ then
makes the second absolute moment vanish for Δ < 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT

variable {n k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x p : Point 2}
  {y : Config 2 n}

theorem gate_derivative_inner (hx : x ∈ tsupport (fderiv ℝ (gate k p))) :
    width k ≤ radius (x-p) := by
  by_contra! h
  have ht : Continuous (fun z => radius (z-p)) :=
    Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  have he : gate k p =ᶠ[𝓝 x] 0 := by
    filter_upwards [(ht.tendsto x).eventually_lt_const h] with z hz
    exact gate_zero hz.le
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) (tsupport_fderiv_subset ℝ hx)

theorem gate_rescale (k : ℕ) (p x : Point 2) :
    gate k p x = gate 0 0 ((2:ℝ)^k • (x-p)) := by
  simp only [gate, radialCut, sub_zero, pow_zero, one_pow, one_mul,
    Geometry.radius_smul (by positivity : (0:ℝ) ≤ 2^k), mul_pow]

theorem exists_gate_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ k (p x : Point 2) (a : Fin 3),
      |fderiv ℝ (gate k p) x (Pi.single a 1)| ≤ D / width k := by
  have hc : HasCompactSupport (fderiv ℝ (gate 0 0)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((gate_derivative_support 0 0).trans Set.sdiff_subset)
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous
    ((gate_smooth 0 0).continuous_fderiv (by simp))
  refine ⟨|D| + 1, by positivity, fun k p x a => ?_⟩
  let A : Point 2 → Point 2 := fun z => (2:ℝ)^k • (z-p)
  have hA : HasFDerivAt A ((2:ℝ)^k • ContinuousLinearMap.id ℝ (Point 2)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul ((2:ℝ)^k)
  have he : gate k p = (gate 0 0) ∘ A := funext (gate_rescale k p)
  have hd := ((gate_smooth 0 0).differentiable (by simp) (A x)).hasFDerivAt.comp x hA
  rw [he, hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (gate 0 0) (A x)).le_opNorm _).trans ?_
  rw [norm_smul_of_nonneg (by positivity : (0:ℝ) ≤ 2^k), Pi.norm_single, norm_one,
    mul_one, width, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((hD _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

/-- The local pointwise estimate on a single transition shell. All magnetic
centers other than the given point remain at positive separation. -/
def HasShellBound (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) (L : Set (Config 2 n)),
    IsCompact L → (∀ y ∈ L, Function.Injective y) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ y ∈ L,
        ∀ x ∈ tsupport (fderiv ℝ (gate k (y i))),
          |entry G l y a b x| ≤ C * width k ^ (-3-Δ)

private theorem quadratic_cost (l : Fin n → Fin 2) (i : Fin n) (b : Fin 3)
    (D : ℝ) (hD : 0 < D)
    (hcut : ∀ k (p x : Point 2) (a : Fin 3),
      |fderiv ℝ (gate k p) x (Pi.single a 1)| ≤ D / width k)
    (C : Fin 3 → ℝ) (hC : ∀ a, 0 ≤ C a)
    (hb : ∀ a, ∀ x ∈ tsupport (fderiv ℝ (gate k (y i))),
      |entry G l y a b x| ≤ C a * width k ^ (-3-Δ)) :
    |quadratic G l i b k y| ≤
      (32 * (∑ a, C a) * D * volume.real (Metric.ball (0 : Point 2) 1)) *
        width k ^ (1-Δ) := by
  let r := width k
  have hr : 0 < r := width_pos _
  have hsum : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun a _ => hC a
  have he (x : Point 2) :
      |traction G l k y i b x| ≤ ((∑ a, C a) * r^(-3-Δ)) * (D/r) := by
    by_cases hx : x ∈ tsupport (fderiv ℝ (gate k (y i)))
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hb a x hx) (hcut _ _ _ _) (abs_nonneg _)
        (mul_nonneg (hC _) (Real.rpow_nonneg hr.le _))
    · have ht : x ∉ tsupport (traction G l k y i b) := fun h => hx (traction_support _ _ _ _ _ _ h)
      rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      positivity
  let S := Metric.closedBall (y i) (2*r)
  let A := ((∑ a, C a) * r^(-3-Δ)) * (D/r) * (2*r)^2
  have hS : IsCompact S := isCompact_closedBall _ _
  have hmajor (x : Point 2) :
      ‖|traction G l k y i b x| * ‖x-y i‖^2‖ ≤ S.indicator (fun _ => A) x := by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hd : ‖x-y i‖ ≤ 2*r := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
      exact mul_le_mul (he x) (pow_le_pow_left₀ (norm_nonneg _) hd _)
        (sq_nonneg _) (by positivity)
    · have ht : x ∉ tsupport (traction G l k y i b) := fun h =>
        hx (gate_derivative_support k (y i) (traction_support _ _ _ _ _ _ h)).1
      rw [image_eq_zero_of_notMem_tsupport ht, abs_zero, zero_mul, Set.indicator_of_notMem hx]
  have hi : Integrable (S.indicator (fun _ => A)) :=
    (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
  rw [quadratic, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ hmajor)).trans_eq ?_
  rw [integral_indicator hS.measurableSet, setIntegral_const, smul_eq_mul]
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [show S = Metric.closedBall (y i) (2*r) by rfl,
    Measure.addHaar_real_closedBall _ _ (by positivity), hdim]
  have hh : r^(1-Δ) = r^(-3-Δ) * r^4 := by
    rw [← Real.rpow_add_natCast hr.ne']
    congr 1
    push_cast
    ring
  change _ = _ * r^(1-Δ)
  rw [hh]
  unfold A
  field_simp
  ring

theorem HasShellBound.quadraticLimit (hb : HasShellBound G Δ) (hΔ : Δ < 1) :
    QuadraticLimit G := by
  intro m l i b
  have hp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have ht : Tendsto (fun k => width k ^ (1-Δ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using width_tendsto.rpow_const (.inr hp.le)
  apply ShellLimit.of_bound_zero ht
  intro L hL hsep
  choose C hC hc using fun a => hb m l i a b L hL hsep
  obtain ⟨D, hD, hd⟩ := exists_gate_bound
  refine ⟨32 * (∑ a, C a) * D * volume.real (Metric.ball (0 : Point 2) 1), ?_⟩
  filter_upwards [eventually_all.mpr hc] with k hk y hy
  exact quadratic_cost l i b D hD hd C hC fun a => hk a y hy

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

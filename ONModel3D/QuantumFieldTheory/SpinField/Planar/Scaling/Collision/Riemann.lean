module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact identity between the lattice covariance and the two-cell
integral at positive spacing. Fubini applies to signed Schwartz windows
by the unit spin bound, even when the two cell labels coincide. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics.PhaseDiagram (continuous_spin)

variable {ν : State} {S : LatticeFamily} {a : Spacing}

private def reading (a : Spacing) (f : RealTest) (σ : SpinConfiguration 2) (x : Point 2) : ℝ :=
  f (rounded a x) * (σ (cell a x)).val 0

private theorem measurable_reading (a : Spacing) (f : RealTest) :
    Measurable (Function.uncurry (reading a f)) := by
  have hm : Measurable (fun u : SpinConfiguration 2 × Site => (u.1 u.2).val 0) :=
    measurable_from_prod_countable_left fun i =>
      ((EuclideanSpace.proj 0).continuous.comp (continuous_spin 2 i)).measurable
  exact ((f.continuous.measurable.comp (measurable_rounded a)).comp measurable_snd).mul
    (hm.comp (measurable_fst.prodMk ((measurable_cell a).comp measurable_snd)))

private theorem reading_le (a : Spacing) (f : RealTest) (σ : SpinConfiguration 2) (x : Point 2) :
    ‖reading a f σ x‖ ≤ |f (rounded a x)| := by
  rw [reading, norm_mul, Real.norm_eq_abs (f _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((PiLp.norm_apply_le (σ (cell a x)).val 0).trans_eq (norm_eq_of_mem_sphere _))

private theorem integral_reading (hS : IsRawField S) (ha : a.val ≤ 1)
    (f : RealTest) (σ : SpinConfiguration 2) :
    S a σ (componentTest 0 f) = ∫ x, reading a f σ x := by
  have hi : Integrable (reading a f σ) :=
    (integrable_rounded f ha).abs.mono'
      ((measurable_reading a f).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (reading_le a f σ))
  refine Eq.trans ?_ (OrderedPhase.integral_grid_real a
    (fun i => f (latticePoint a.val i) * (σ i).val 0) hi).symm
  symm
  apply HasSum.tsum_eq
  refine ((hS a).2 σ (componentTest 0 f)).congr_fun fun i => ?_
  rw [inner_componentTest, show (⟨1, zero_lt_one⟩ : Spacing).val = 1 from rfl, mul_one]
  rfl

private def productReading (a : Spacing) (f g : RealTest)
    (σ : SpinConfiguration 2) (u : Point 2 × Point 2) : ℝ :=
  reading a f σ u.1 * reading a g σ u.2

private theorem measurable_productReading (a : Spacing) (f g : RealTest) :
    Measurable (Function.uncurry (productReading a f g)) := by
  have hf : Measurable (fun u : SpinConfiguration 2 × Point 2 × Point 2 => (u.1, u.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable (fun u : SpinConfiguration 2 × Point 2 × Point 2 => (u.1, u.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h := ((measurable_reading a f).comp hf).mul ((measurable_reading a g).comp hg)
  change Measurable ((fun u : SpinConfiguration 2 × Point 2 × Point 2 => reading a f u.1 u.2.1) *
    fun u => reading a g u.1 u.2.2)
  simpa only [Function.comp_def, Function.uncurry] using h

private theorem integrable_productReading (ν : State) (f g : RealTest) (ha : a.val ≤ 1) :
    Integrable (Function.uncurry (productReading a f g)) (ν.toMeasure.prod volume) := by
  have hi : Integrable (fun u : Point 2 × Point 2 => |f (rounded a u.1)| * |g (rounded a u.2)|) :=
    (integrable_rounded f ha).abs.mul_prod (integrable_rounded g ha).abs
  refine (hi.comp_snd ν.toMeasure).mono' (measurable_productReading a f g).aestronglyMeasurable ?_
  filter_upwards with u
  change ‖reading a f u.1 u.2.1 * reading a g u.1 u.2.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (reading_le _ _ _ _) (reading_le _ _ _ _) (norm_nonneg _) (abs_nonneg _)

private theorem integral_productReading (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (a : Spacing) (f g : RealTest) (u : Point 2 × Point 2) :
    2 * (z a).val ^ 2 * (∫ σ, productReading a f g σ u ∂ν.toMeasure) =
      grid ν z a u.1 u.2 * f (rounded a u.1) * g (rounded a u.2) := by
  have hi := Mesh.input_of_free hν
  have h := hi.symmetric.coordinate_pair hi.reflected.stationary 0 (cell a u.2) (cell a u.1)
  have he (σ : SpinConfiguration 2) : productReading a f g σ u =
      f (rounded a u.1) * g (rounded a u.2) *
        ((σ (cell a u.2)).val 0 * (σ (cell a u.1)).val 0) := by
    unfold productReading reading
    ring
  simp only [he, integral_const_mul, h, grid, Threshold.twoPoint_eq]
  norm_num
  ring

/-- The two factors of cell volume are exactly the two spatial integrations.
The factor two converts the single-coordinate covariance to a dot product. -/
theorem pair_grid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (f g : RealTest) (a : Spacing) (ha : a.val ≤ 1) :
    pair (law ν S z a) f g = ∫ u : Point 2 × Point 2,
      grid ν z a u.1 u.2 * f (rounded a u.1) * g (rounded a u.2) := by
  have he (σ : SpinConfiguration 2) :
      ((z a).val • S a σ) (componentTest 0 f) * ((z a).val • S a σ) (componentTest 0 g) =
        (z a).val ^ 2 * ∫ u, productReading a f g σ u := by
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, integral_reading hS ha,
      integral_reading hS ha, mul_mul_mul_comm, ← sq]
    exact congrArg _ (integral_prod_mul (reading a f σ) (reading a g σ)).symm
  have hc : Continuous (fun ω : Field 2 => ω (componentTest 0 f) * ω (componentTest 0 g)) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  rw [pair, windowPair, law, ProbabilityMeasure.toMeasure_map,
    integral_map ((lattice_scaled hS z) a).1.aemeasurable hc.aestronglyMeasurable]
  simp only [he, integral_const_mul]
  rw [integral_integral_swap (integrable_productReading ν f g ha), ← mul_assoc,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (integral_productReading hν z a f g))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end

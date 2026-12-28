module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable

/-! Measurability of the local Taylor measurements. Sensor positions may
depend on any measurable design. No differentiability in the design or
its cutoff is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology ContDiff
open Matrix


variable {Ω : Type} [MeasurableSpace Ω] {x y z : Ω → Point 2}

private theorem measurable_cross (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a' => x a' ⨯₃ y a') := by
  apply Measurable.of_eval
  intro i
  rw [show (fun a' => (x a' ⨯₃ y a') i) =
    (fun a' => ![x a' 1 * y a' 2 - x a' 2 * y a' 1,
      x a' 2 * y a' 0 - x a' 0 * y a' 2, x a' 0 * y a' 1 - x a' 1 * y a' 0] i) from rfl]
  fin_cases i <;> dsimp <;> fun_prop

private theorem measurable_dot (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a' => x a' ⬝ᵥ y a') := by
  unfold dotProduct
  fun_prop

attribute [local fun_prop] measurable_cross measurable_dot

private theorem measurable_interval {f : Ω → ℝ → ℝ} (hf : Measurable f.uncurry) :
    Measurable (fun p => ∫ t in (0:ℝ)..1, f p t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 1))).measurable

theorem measurable_triangle {v : Point 2 → Point 2} (hv : Measurable v)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun p => Flux.triangle v (x p) (y p) (z p)) := by
  unfold Flux.triangle
  apply measurable_interval
  unfold Function.uncurry
  apply measurable_interval
  unfold Function.uncurry Flux.point Flux.ray
  fun_prop

theorem measurable_rigid {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) :
    Measurable (Flux.rigid v) := by
  have ha : Continuous (fun p => Flux.angular (fderiv ℝ v p)) := by
    have hd := hv.continuous_fderiv (by simp)
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [Flux.angular] <;> fun_prop
  exact (hv.continuous.measurable.sub (measurable_cross measurable_id ha.measurable)).prodMk
    ha.measurable

private theorem measurable_arm {p : Ω → Chain.Probe} (hx : Measurable x) (hp : Measurable p) :
    Measurable (fun a' => Chain.arm (x a') (p a')) := by
  unfold Chain.arm
  fun_prop

private theorem measurable_global (hx : Measurable x) (b : Chain.Label) :
    Measurable (fun a' => Chain.globalProbe (x a') b) := by
  unfold Chain.globalProbe Chain.moment
  fun_prop

private theorem measurable_velocity {p : Ω → Chain.Motion}
    (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun a' => Chain.velocity (p a') (x a')) := by
  unfold Chain.velocity
  fun_prop

attribute [local fun_prop] measurable_arm measurable_global measurable_velocity

variable {p q r : Ω → Chain.Probe} {F : Ω → Chain.Motion}

private theorem measurable_first (hx : Measurable x) (hF : Measurable F)
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun a' => Chain.first (x a') (F a') (p a') (q a')) := by
  unfold Chain.first
  fun_prop

private theorem measurable_polar (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun a' => Chain.polar (x a') (y a') (z a')) := by
  unfold Chain.polar
  fun_prop

private theorem measurable_triVolume (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) :
    Measurable (fun a' => Chain.triVolume (p a') (q a') (r a')) := by
  unfold Chain.triVolume
  fun_prop

attribute [local fun_prop] measurable_first measurable_polar measurable_triVolume

private theorem measurable_second (hx : Measurable x) (hy : Measurable y)
    (hF : Measurable F) (hp : Measurable p) (hq : Measurable q) (hr : Measurable r) :
    Measurable (fun a' => Chain.second (x a') (y a') (F a') (p a') (q a') (r a')) := by
  dsimp only [Chain.second, Chain.angular, Chain.axial, Chain.vertex, Chain.center]
  fun_prop

attribute [local fun_prop] measurable_second

private theorem measurable_rigidFlux (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) (hF : Measurable F) :
    Measurable (fun a' => Chain.rigidFlux (F a') (x a') (y a') (z a')) := by
  unfold Chain.rigidFlux Chain.centroid
  fun_prop

attribute [local fun_prop] measurable_rigidFlux

theorem measurable_coefficient {J : Point 2 → Chain.Motion}
    {H : Point 2 → Point 2 → Point 2 → ℝ} (hJ : Measurable J)
    (hH : ∀ x y z : Ω → Point 2, Measurable x → Measurable y → Measurable z →
      Measurable (fun a' => H (x a') (y a') (z a'))) {n : ℕ}
    {X : Ω → Fin n → Point 2} (hX : Measurable X) (b : Fin n → Posterior.Axis) :
    Measurable fun a' => Chain.coefficient J H n (X a') b := by
  by_cases h₂ : n = 2
  · subst n
    simp only [Chain.coefficient, Chain.two]
    fun_prop
  by_cases h₃ : n = 3
  · subst n
    have ht := hH (fun a' => X a' 0) (fun a' => X a' 1) (fun a' => X a' 2)
      (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [Chain.coefficient, Chain.three, Chain.delta, Chain.centroidMotion]
    refine Measurable.add ?_ (Measurable.mul (Measurable.sub ?_ ht) ?_) <;> fun_prop
  simp only [Chain.coefficient_zero h₂ h₃]
  exact measurable_const

variable {I : Type} {D : Ω → Grid.Table I} {M : ℝ} {e : Ω → Point 2}

theorem measurable_affine (hp : Grid.MeasurablePlan M D) (A : Tensor)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Measurable (fun t => affine A (D t) n i b) :=
  (Chain.continuous_weight n A b).measurable.comp (Measurable.of_eval fun j => hp.pos (i j))

theorem measurable_points (hp : Grid.MeasurablePlan M D) (he : Measurable e)
    (h : ℝ) (o : Point 2) (n : ℕ) (i : Fin n → I) :
    Measurable (fun t => points (D t) h o (e t) n i) :=
  Measurable.of_eval (fun j => ((hp.pos (i j)).const_smul h).add (measurable_const.add he))

theorem measurable_correction (hp : Grid.MeasurablePlan M D) (he : Measurable e)
    {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) (h : ℝ) (o : Point 2)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Measurable (fun t => correction v (D t) h o (e t) n i b) :=
  measurable_const.mul (measurable_coefficient (J := Flux.rigid v) (H := Flux.triangle v)
    (measurable_rigid hv) (fun _ _ _ => measurable_triangle hv.continuous.measurable)
    (measurable_points hp he h o n i) b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end

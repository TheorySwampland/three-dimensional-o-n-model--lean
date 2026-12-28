module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Moment
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Arbitrary measurable magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup continuous_spin)
open Grid (Law turn)
open scoped Topology

open Real

abbrev Weight := Point 2 → ℝ

structure WindowBound (N : ℝ) (f : Weight) : Prop where
  measurable : Measurable f
  bound : ∀ x, |f x| ≤ exp N
  support : ∀ x, x ∉ cube (exp N) → f x = 0

def rotate (g : SpinGroup 3) (f : Weight) : Weight := f ∘ turn g⁻¹

@[simp] theorem rotate_one (f : Weight) : rotate 1 f = f := by
  unfold rotate
  rw [inv_one]
  rfl

def read (ν : Law) (R : ℝ) (f : Weight) (i : Fin 2) (σ : SpinConfiguration 2) : ℝ :=
  ∫ x, f x * (magneticUnit ν R * (σ (site R x)).val i)

variable {ν : Law} {N R : ℝ} {n : ℕ} {f : Weight}

private def changeFrame (g : SpinGroup 3) : Point 2 ≃ᵐ Point 2 where
  toFun := turn g
  invFun := turn g⁻¹
  left_inv x := Grid.turn_inv _ x
  right_inv x := by simpa only [inv_inv] using Grid.turn_inv g⁻¹ x
  measurable_toFun := (Root.Frame.turn_preserving _).measurable
  measurable_invFun := (Root.Frame.turn_preserving _).measurable

theorem read_rotate (hf : WindowBound N f) (ν : Law) (R : ℝ)
    (g : SpinGroup 3) (i : Fin 2) (σ : SpinConfiguration 2) :
    read ν R (rotate g f) i σ =
      ∫ x in cube (exp N), f x * (magneticUnit ν R * (σ (site R (turn g x))).val i) := by
  have hm : MeasurePreserving (changeFrame g) volume volume := Root.Frame.turn_preserving g
  rw [read, ← hm.integral_comp' _]
  change (∫ x, f (turn g⁻¹ (turn g x)) * (magneticUnit ν R * (σ (site R (turn g x))).val i)) = _
  simp only [Grid.turn_inv]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hf.support x hx, zero_mul])).symm

theorem spin_measurable (i : Fin 2) :
    Measurable (fun z : SpinConfiguration 2 × Site => (z.1 z.2).val i) :=
  measurable_from_prod_countable_left fun x =>
    ((EuclideanSpace.proj i).continuous.comp (continuous_spin 2 x)).measurable

theorem spin_le (σ : SpinConfiguration 2) (x : Site) (i : Fin 2) :
    ‖(σ x).val i‖ ≤ 1 := (PiLp.norm_apply_le _ _).trans_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using (σ x).property)

def product (f : Fin n → Weight) (x : Config 2 n) : ℝ := ∏ i, f i (x i)

theorem product_measurable {f : Fin n → Weight} (hf : ∀ i, WindowBound N (f i)) :
    Measurable (product f) :=
  Finset.measurable_prod _ fun i _ => (hf i).measurable.comp (measurable_pi_apply i)

theorem product_le {f : Fin n → Weight} (hf : ∀ i, WindowBound N (f i)) (x : Config 2 n) :
    |product f x| ≤ exp N ^ n := by
  rw [product, Finset.abs_prod, ← Fin.prod_const n]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (hf i).bound _)

theorem read_product (ν : Law) (R : ℝ) {f : Fin n → Weight}
    (hf : ∀ i, WindowBound N (f i)) (l : Fin n → Fin 2) (g : SpinGroup 3) :
    (∫ σ, ∏ i, read ν R (rotate g (f i)) (l i) σ ∂ν.toMeasure) =
      smeared ν R N l (product f) g := by
  let ρ := (volume : Measure (Config 2 n)).restrict (region n (exp N))
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (region_finite _ _)
  let F := fun (σ : SpinConfiguration 2) (x : Config 2 n) =>
    ∏ i, f i (x i) * (magneticUnit ν R * (σ (site R (turn g (x i)))).val (l i))
  have hmeas : Measurable (Function.uncurry F) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hi : Measurable (fun p : SpinConfiguration 2 × Config 2 n => p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((hf i).measurable.comp hi).mul (measurable_const.mul ((spin_measurable _).comp
      (measurable_fst.prodMk ((measurable_site R).comp
        ((Root.Frame.turn_preserving g).measurable.comp hi)))))
  have hi : Integrable (Function.uncurry F) (ν.toMeasure.prod ρ) := by
    refine (integrable_const ((exp N * ‖magneticUnit ν R‖)^n)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    unfold Function.uncurry F
    rw [norm_prod, ← Fin.prod_const n]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs (f i _)]
    exact mul_le_mul ((hf i).bound _) (mul_le_of_le_one_right (norm_nonneg _) (spin_le _ _ _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (exp_pos _).le
  have hprod (σ : SpinConfiguration 2) :
      (∏ i, read ν R (rotate g (f i)) (l i) σ) = ∫ x, F σ x ∂ρ := by
    simp only [read_rotate (hf _), ρ, region_measure]
    exact (integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => Point 2)
      (μ := fun _ => volume.restrict (cube (exp N))) (fun i x =>
        f i x * (magneticUnit ν R * (σ (site R (turn g x))).val (l i)))).symm
  rw [show (fun σ => ∏ i, read ν R (rotate g (f i)) (l i) σ) =
    (fun σ => ∫ x, F σ x ∂ρ) from funext hprod, integral_integral_swap hi]
  simp only [smeared, product, pointMoment, spinMoment, F, Finset.prod_mul_distrib,
    Fin.prod_const, Function.comp_apply, integral_const_mul, ρ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end

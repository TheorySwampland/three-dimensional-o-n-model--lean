module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition

/-! A scalar primitive and the trace-free tensor are read in the
same radial space and in the same magnetic unit. The primitive
identity is imposed only on separated Euclidean readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter QFTInfra.Foundation QFTInfra.CFT
open Stress (Tensor)
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Internal evaluate evaluate_smooth)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

abbrev ScalarEntries := (n : ℕ) → (Fin n → Fin 2) → Config 2 n → Point 2 → ℝ

structure Primitive (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (F : Entries) where
  tensor : Fin 3 → Fin 3 → Space G Δ
  scalar : Space G Δ
  value : ScalarEntries
  trace : ∑ i, tensor i i = 0
  degree : ∀ i j, Eigen G Δ 3 (tensor i j)
  dimension : Eigen G Δ 3 scalar
  fixed : ∀ B : Tensor, B.transpose * B = 1 → spatial G Δ B scalar = scalar
  internal : Internal scalar
  entries : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n)
    (x : Point 2), Function.Injective (Fin.cons x y) → ∀ i j,
    F n l y i j x = ((Real.sqrt 2)^n)⁻¹ * evaluate G Δ l x y (tensor i j)
  readings : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n)
    (x : Point 2), Function.Injective (Fin.cons x y) →
    value n l y x = ((Real.sqrt 2)^n)⁻¹ * evaluate G Δ l x y scalar
  derivative : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n)
    (x : Point 2), Function.Injective (Fin.cons x y) → ∀ j,
    fderiv ℝ (value n l y) x (Rotation.axis j) =
      ∑ i, fderiv ℝ (F n l y i j) x (Rotation.axis i)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {F : Entries}
    {n : ℕ} {x : Point 2} {y : Config 2 n}

private theorem nearby (hi : Function.Injective (Fin.cons x y)) :
    ∀ᶠ z in 𝓝 x, Function.Injective (Fin.cons z y) := by
  have hu : Continuous fun z => (Fin.cons z y : Config 2 (n+1)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases
    · simpa only [Fin.cons_zero] using (continuous_id' : Continuous fun z : Point 2 => z)
    · simpa only [Fin.cons_succ] using continuous_const
  exact ((Stress.Fixed.Construction.isOpen_injective_config _).preimage hu).eventually_mem hi

private theorem differential (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v : Space G Δ} (hv : Eigen G Δ 3 v) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x y)) (f : Point 2 → ℝ)
    (he : ∀ z, Function.Injective (Fin.cons z y) →
      f z = ((Real.sqrt 2)^n)⁻¹ * evaluate G Δ l z y v) (w : Point 2) :
    fderiv ℝ f x w = ((Real.sqrt 2)^n)⁻¹ *
      fderiv ℝ (fun z => evaluate G Δ l z y v) x w := by
  have hm : DifferentiableAt ℝ (fun z => evaluate G Δ l z y v) x :=
    ((evaluate_smooth hc hb hv l (p := (x,y)) hi).differentiableAt (by simp)).comp x
      (f := fun z => (z,y)) (differentiableAt_id.prodMk (differentiableAt_const y))
  have hd : f =ᶠ[𝓝 x] fun z => ((Real.sqrt 2)^n)⁻¹ * evaluate G Δ l z y v :=
    (nearby hi).mono he
  rw [hd.fderiv_eq,fderiv_const_mul hm,smul_apply,smul_eq_mul]

theorem Primitive.gradient (v : Primitive G Δ F)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y)) (j : Fin 3) :
    fderiv ℝ (fun z => evaluate G Δ l z y v.scalar) x (Rotation.axis j) =
      ∑ i, fderiv ℝ (fun z => evaluate G Δ l z y (v.tensor i j)) x (Rotation.axis i) := by
  have hv := v.derivative l y x hi j
  have hf (i) := differential hc hb (v.degree i j) l hi (F n l y i j)
    (fun z hz => v.entries l y z hz i j) (Rotation.axis i)
  rw [differential hc hb v.dimension l hi _ (v.readings l y)] at hv
  simp only [hf,← Finset.mul_sum] at hv
  exact mul_left_cancel₀ (by positivity : ((Real.sqrt 2)^n)⁻¹ ≠ 0) hv

theorem Primitive.vanishes (v : Primitive G Δ F) (hz : v.scalar = 0)
    (t : ℝ) (ht : 0 < t) (p : Probe) : divergence F t p = 0 := by
  have hi := p.separated ht
  have he : v.value p.n p.label p.position =ᶠ[𝓝 (axisPoint (-t))] fun _ => 0 := by
    filter_upwards [nearby hi] with z h
    rw [v.readings p.label p.position z h,hz,map_zero,mul_zero]
  rw [divergence,← v.derivative p.label _ _ hi,he.fderiv_eq]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

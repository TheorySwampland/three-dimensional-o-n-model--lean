module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Short.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit

/-! At a conformal thermal law, a local tensor of degree three
has zero divergence when read against any positive-time probe.
The change from the dot-product to the component unit is fixed
independently of the position being differentiated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT Stress Filter
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (Gain Internal evaluate evaluate_smooth)
open Stress.Visible.Spin (Family)
open Equator.Rigid.Special.Parity (rotate)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

structure Representation (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (F : Entries) where
  tensor : Family (Space G Δ)
  symmetric : ∀ i j, tensor i j = tensor j i
  traceless : ∑ i, tensor i i = 0
  turns : ∀ B : Tensor, B.transpose * B = 1 → ∀ i j,
    spatial G Δ B (tensor i j) = rotate B tensor i j
  internal : ∀ i j, Internal (tensor i j)
  degree : ∀ i j, Eigen G Δ 3 (tensor i j)
  reads : ∀ (p : Probe) (i j : Fin 3) (x : Point 2), Function.Injective (Fin.cons x p.position) →
    F p.n p.label p.position i j x = ((Real.sqrt 2)^p.n)⁻¹ *
      evaluate G Δ p.label x p.position (tensor i j)

variable {Q : FieldLaw 2} {S : LatticeFamily} {Δ t q : ℝ} {F : Entries}

theorem Representation.conserved (v : Representation (magneticExtension (componentKernel Q)) Δ F)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ) (hΔ : 0 < Δ)
    (hc : Conformal (componentKernel Q) Δ)
    (hg : Gain (spin (magneticExtension (componentKernel Q))) Δ q)
    (hq : 2 < q) (ht : 0 < t) (p : Probe) :
    divergence F t p = 0 := by
  have d := Infrared.Sphere.geometry hS hQ hs hΔ hc
  let G := magneticExtension (componentKernel Q)
  let x := axisPoint (-t)
  have hi := p.separated ht
  have he := exterior d.conformal d.bounded hg hq v.tensor v.symmetric v.traceless
    v.turns v.internal v.degree p.label hi 0
  have hnear : ∀ᶠ y in 𝓝 x, Function.Injective (Fin.cons y p.position) := by
    have hu : Continuous fun y => (Fin.cons y p.position : Config 2 (p.n+1)) := by
      refine continuous_pi fun i => ?_
      cases i using Fin.cases
      · simpa only [Fin.cons_zero] using (continuous_id' : Continuous fun y : Point 2 => y)
      · simpa only [Fin.cons_succ] using continuous_const
    exact ((Fixed.Construction.isOpen_injective_config _).preimage hu).eventually_mem hi
  let a := ((Real.sqrt 2)^p.n)⁻¹
  have hder (i : Fin 3) :
      fderiv ℝ (F p.n p.label p.position i 0) x =
        a • fderiv ℝ (fun y => evaluate G Δ p.label y p.position (v.tensor i 0)) x := by
    have hm : DifferentiableAt ℝ (fun y => evaluate G Δ p.label y p.position
        (v.tensor i 0)) x :=
      ((evaluate_smooth d.conformal d.bounded (v.degree i 0) p.label
        (p := (x,p.position)) hi).differentiableAt (by simp)).comp x
        (f := fun y => (y,p.position))
        (differentiableAt_id.prodMk (differentiableAt_const p.position))
    have heq : F p.n p.label p.position i 0 =ᶠ[𝓝 x]
        fun y => a * evaluate G Δ p.label y p.position (v.tensor i 0) :=
      hnear.mono fun y hy => v.reads p i 0 y hy
    rw [heq.fderiv_eq,fderiv_const_mul hm]
  change ((-(∑ i, fderiv ℝ (F p.n p.label p.position i 0) x (Rotation.axis i)) : ℝ) : ℂ) = 0
  simp only [hder,smul_apply,smul_eq_mul,← Finset.mul_sum]
  have hz : (∑ i, fderiv ℝ (fun z => evaluate G Δ p.label z p.position
      (v.tensor i 0)) x (Rotation.axis i)) = 0 := he
  rw [hz,mul_zero,neg_zero,Complex.ofReal_zero]

theorem Bounds.zero_of_conformal {B : Reflection Q} {C : ℝ} (h : Bounds B F C)
    (v : Representation (magneticExtension (componentKernel Q)) Δ F)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ) (hΔ : 0 < Δ)
    (hc : Conformal (componentKernel Q) Δ)
    (hg : Gain (spin (magneticExtension (componentKernel Q))) Δ q) (hq : 2 < q) :
    h.amplitude = 0 :=
  h.zero fun _ ht => v.conserved hS hQ hs hΔ hc hg hq ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

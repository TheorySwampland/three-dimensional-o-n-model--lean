module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Infinitesimal primary covariance along a finite chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open ScalarStressKernel (dimension transform)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {V U : Point 2 → Point 2}

/-- A primary change of chart through the identity. The reciprocal scale
is used so that each weight is its positive power. -/
structure Curve (V : Point 2 → Point 2) where
  point : ℝ → Point 2 → Point 2
  frame : ℝ → Point 2 → Tensor
  scale : ℝ → Point 2 → ℝ
  point_zero : ∀ u, point 0 u = u
  frame_zero : ∀ u, frame 0 u = 1
  scale_zero : ∀ u, scale 0 u = 1
  velocity : ∀ u, HasDerivAt (fun t => point t u) (V u) 0
  spin : ∀ u (A : Tensor) a b, HasDerivAt
    (fun t => (frame t u * A * (frame t u).transpose) a b) (bracket V u A a b) 0
  rate : ∀ u, HasDerivAt (fun t => scale t u) (-(∑ b, jac V u b b) / 3) 0
  covariance : ∀ {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ},
    G.IsConformal (fun _ => Δ) → ∀ {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
      {x : Config 2 n}, Function.Injective x → ∀ᶠ t in 𝓝 (0:ℝ),
      G n (fun i => transform (frame t (x i)) (l i)) (point t ∘ x) =
        (∏ i, scale t (x i) ^ dimension (fun _ => Δ) (l i)) * G n l x

namespace Curve

variable (P : Curve V)

theorem positions (x : Config 2 n) :
    HasDerivAt (fun t => P.point t ∘ x) (V ∘ x) 0 :=
  hasDerivAt_pi.mpr fun i => P.velocity (x i)

theorem initial (x : Config 2 n) : P.point 0 ∘ x = x := funext fun i => P.point_zero (x i)

theorem along {F : Config 2 n → ℝ} (hf : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t => F (P.point t ∘ x)) (fderiv ℝ F x (V ∘ x)) 0 := by
  have hd : HasFDerivAt F (fderiv ℝ F x) (P.point 0 ∘ x) := by
    rw [P.initial]
    exact hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 (P.positions x)

theorem separated (hx : Function.Injective x) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (P.point t ∘ x) := by
  have h := (P.positions x).continuousAt.tendsto
  rw [P.initial] at h
  exact h.eventually ((Fixed.Construction.isOpen_injective_config _).eventually_mem hx)

theorem factor (u : Point 2) (d : ℝ) :
    HasDerivAt (fun t => P.scale t u ^ d) (-(d/3 * ∑ b, jac V u b b)) 0 := by
  refine ((P.rate u).rpow_const (p := d) (.inl (by simp [P.scale_zero]))).congr_deriv ?_
  rw [P.scale_zero,Real.one_rpow]
  ring

theorem factors (d : Fin n → ℝ) (x : Config 2 n) (c : ℝ) :
    HasDerivAt (fun t => (∏ i, P.scale t (x i) ^ d i) * c)
      (-(∑ i, d i / 3 * (∑ b, jac V (x i) b b) * c)) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => P.scale t (x i) ^ d i)
    (f' := fun i => -(d i / 3 * ∑ b, jac V (x i) b b))
    (fun i _ => P.factor (x i) (d i))
  simpa only [P.scale_zero,Real.one_rpow,Finset.prod_const_one,one_smul,
    Finset.sum_mul,neg_mul,Finset.sum_neg_distrib] using h.mul_const c


/-- Summing the slot actions is exactly differentiating the position
and weight terms. The extra summand allows a moving tensor frame. -/
theorem total (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) {c : ℝ}
    (hd : HasDerivAt (fun t =>
      G n (fun i => transform (P.frame t (x i)) (l i)) (P.point t ∘ x))
      (fderiv ℝ (G n l) x (V ∘ x) + c) 0) :
    (∑ i, localAction (dimension (fun _ => Δ) (l i)) (G n l) x V i) + c = 0 := by
  have he := hd.unique ((P.factors (fun i => dimension (fun _ => Δ) (l i)) x
    (G n l x)).congr_of_eventuallyEq (P.covariance hg l hx))
  have hv : (∑ i, Pi.single i (V (x i))) = V ∘ x := Finset.univ_sum_single (V ∘ x)
  simp only [localAction, Finset.sum_add_distrib, ← map_sum, hv]
  linarith only [he]

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global
end

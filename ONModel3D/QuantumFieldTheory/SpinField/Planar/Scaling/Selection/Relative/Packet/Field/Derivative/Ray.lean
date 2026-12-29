module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Step
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The private law extends polynomially along every signed direction.
The product rule differentiates exactly one input factor at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

def ray (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    (ω : Field 2) (b : A) (t : ℝ) :=
  ∑ x : ↥K.cell → A, (∏ j : ↥K.cell, ((W.law (child Δ m ω j.val)).mass (x j) +
    t * V (child Δ m ω j.val) (x j))) * (K.rule x).mass b

theorem ray_zero (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    (ω : Field 2) (b : A) :
    ray Δ K W V ω b 0 = ((Sensor.step Δ K W).law ω).mass b := by
  simp only [ray,zero_mul,add_zero]
  rfl

theorem ray_update (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    {t : ℝ} {U : Reader A} (ht : signed U W = t • V) (ω : Field 2) (b : A) :
    ray Δ K W V ω b t = ((Sensor.step Δ K U).law ω).mass b := by
  have he (w : Field 2) (a : A) : (W.law w).mass a + t * V w a = (U.law w).mass a := by
    have hu := congrFun (congrFun ht w) a
    change (U.law w).mass a - (W.law w).mass a = _ at hu
    exact (sub_eq_iff_eq_add'.mp hu).symm
  simp only [ray,he]
  rfl

theorem derivative (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    (ω : Field 2) (b : A) :
    HasDerivAt (ray Δ K W V ω b) ((G Δ K W V) ω b) 0 := by
  let p (x : ↥K.cell → A) (j : ↥K.cell) := (W.law (child Δ m ω j.val)).mass (x j)
  let v (x : ↥K.cell → A) (j : ↥K.cell) := V (child Δ m ω j.val) (x j)
  have h (x : ↥K.cell → A) (j : ↥K.cell) :
      HasDerivAt (fun t => p x j + t * v x j) (v x j) 0 :=
    (hasDerivAt_mul_const _).const_add _
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => h x j)).mul_const ((K.rule x).mass b)
  refine hs.congr_deriv ?_
  simp only [zero_mul,add_zero,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end

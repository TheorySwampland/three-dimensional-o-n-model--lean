module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Local

/-! Uniform endpoint data for the unlabelled activity. The norm
of the lifted right inverse is bounded as a composite, before
any estimate on a separate inverse propagation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

structure Data (E U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  Q : ℕ → E →L[ℝ] U
  S : ℕ → U →L[ℝ] E
  A : ℕ → E →L[ℝ] E
  R : ℕ → U →L[ℝ] U
  J : U →L[ℝ] E
  project : ∀ j x, Q j (S j x) = x
  start : ∀ x, Q 0 (J x) = x
  right : ∀ j x, Q (j+1) (A j (S j (R j x))) = x

namespace Data
variable (d : Data E U)

def lift : ℕ → U →L[ℝ] E
  | 0 => d.J
  | j+1 => (d.A j).comp ((d.S j).comp (d.R j))

theorem read (j : ℕ) (x : U) : d.Q j (d.lift j x) = x := by
  cases j with
  | zero => exact d.start x
  | succ j => exact d.right j x

structure Bounds (C b D γ : ℝ) : Prop where
  read : ∀ j, ‖d.Q j‖ ≤ C
  insert : ∀ j, ‖d.S j‖ ≤ C
  lift : ∀ j, ‖d.lift j‖ ≤ C
  back : ∀ j, ‖d.R j‖ ≤ C * boost b D
  high : ∀ j x, d.Q j x = 0 → ‖d.A j x‖ ≤ C * b ^ (3-γ) * ‖x‖

/-- Work on the physical variables, with a small Lipschitz
remainder on the entire ball. The microscopic map is the only
inhomogeneous term. -/
structure Local (init : U → E) (step : ℕ → E → E) (r η : ℝ) : Prop where
  zero : ∀ j, step j 0 = 0
  initial : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
    ‖init x - d.J x - (init y - d.J y)‖ ≤ η * ‖x-y‖
  layer : ∀ j x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
    ‖step j x - d.A j x - (step j y - d.A j y)‖ ≤ η * ‖x-y‖


theorem regular {init : U → E} {step : ℕ → E → E} {K s η : ℝ}
    {J : U → U →L[ℝ] E} {A : ℕ → E → E →L[ℝ] E}
    (hi : Reference.Tuning.Regular init J r K)
    (ht : ∀ j, Reference.Tuning.Regular (step j) (A j) r K)
    (hz : ∀ j, step j 0 = 0) (hs : s ≤ r) (hη : K*s+a ≤ η)
    (hJ : ‖J 0 - d.J‖ ≤ a) (hA : ∀ j, ‖A j 0 - d.A j‖ ≤ a) :
    d.Local init step s η := by
  refine ⟨hz,fun x hx y hy => ?_,fun j x hx y hy => ?_⟩
  · exact (Reference.Response.residual hi hs hJ hx hy).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  exact (Reference.Response.residual (ht j) hs (hA j) hx hy).trans
    (mul_le_mul_of_nonneg_right hη (norm_nonneg _))

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end

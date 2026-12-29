module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Thermal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Closing a bounded transfer experiment against thermal endpoint tests -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


open Matrix

variable {n : ℕ} {b d : ℕ+}

/-- Normalized reading of a matrix on one cut of the periodic cylinder. -/
def close (q : ℕ+) (U : Matrix (Layer n b d) (Layer n b d) ℂ) : ℂ :=
  (U * layer n b d ^ q.val).trace / (Z n q b d : ℂ)

def extend (q : ℕ+) (D : ℕ) : ℕ+ := ⟨q.val + D, Nat.add_pos_left q.pos _⟩

/-- The matrix between the two tests accounts for D transfer steps. -/
def trial (q : ℕ+) (D : ℕ) (U M V : Matrix (Layer n b d) (Layer n b d) ℂ) : ℂ :=
  (Uᴴ * M * V * layer n b d ^ q.val).trace / (Z n (extend q D) b d : ℂ)

private theorem ratios {x y u v w : ℝ} (hu : 0 < u) (hv : 0 < v) :
    w^2 * (x*y) / v^2 = (w*u/v)^2 * (x/u*(y/u)) := by
  field_simp

theorem trial_bound (q : ℕ+) (D : ℕ)
    (U M V : Matrix (Layer n b d) (Layer n b d) ℂ)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hM : ‖M‖ ≤ ‖layer n b d‖ ^ D * δ)
    (hZ : ‖layer n b d‖ ^ D * Z n q b d ≤ (1+ε) * Z n (extend q D) b d) :
    ‖trial q D U M V‖^2 ≤ ((1+ε)*δ)^2 * (‖close q (Uᴴ*U)‖ * ‖close q (Vᴴ*V)‖) := by
  let A := layer n b d ^ q.val
  have hU := Z_pos n q b d
  have hV := Z_pos n (extend q D) b d
  have h := thermal_cauchy U M V ((layer_pos n b d).pow q.val)
  have h' : (Uᴴ * U * A).trace.re * (Vᴴ * V * A).trace.re ≤
      ‖(Uᴴ * U * A).trace‖ * ‖(Vᴴ * V * A).trace‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (norm_nonneg _)
  have hg := h.trans (mul_le_mul_of_nonneg_left h' (sq_nonneg _))
  have hr : ‖M‖ * Z n q b d / Z n (extend q D) b d ≤ (1+ε)*δ := by
    rw [div_le_iff₀ hV]
    refine (mul_le_mul_of_nonneg_right hM hU.le).trans ?_
    rw [mul_right_comm,mul_right_comm (1+ε)]
    exact mul_le_mul_of_nonneg_right hZ hδ
  simp only [trial,close,norm_div,Complex.norm_real,Real.norm_of_nonneg hU.le,
    Real.norm_of_nonneg hV.le,div_pow]
  refine (div_le_div_of_nonneg_right hg (sq_nonneg _)).trans ?_
  rw [ratios hU hV]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end

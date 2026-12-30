module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A primitive correction is a genuine lattice scalar. Its contribution
to the divergence is precisely the gradient removed at the current wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter

variable {ν : Grid.Law} {V : Fin 3 → Observable} {R x y B e : ℝ} {A Z : Observable}

def shell (R x : ℝ) := exp x * R

def defect (R : ℝ) (V : Fin 3 → Observable) (A : Observable) :=
  V + (1/3 : ℝ) • grad R A

def correct (x : ℝ) (A Z : Observable) := A - (3*exp x) • Z

structure Form (ν : Grid.Law) (R x : ℝ) (A : Observable) : Prop where
  scalar : Scalar A
  localize : Reading ν (shell R x / 4) A

theorem shell_pos (hR : 0 < R) (x : ℝ) : 0 < shell R x := mul_pos (exp_pos _) hR

theorem shell_mono (hR : 0 < R) (h : x ≤ y) : shell R x ≤ shell R y :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hR.le

theorem shell_step (hB : 0 < B) (R x : ℝ) : shell R (x + log B) = B * shell R x := by
  rw [shell,shell,exp_add,exp_log hB]
  ring

theorem Form.zero (ν : Grid.Law) (R x : ℝ) : Form ν R x 0 := ⟨Scalar.zero,Reading.zero _ _⟩

theorem Form.mono (h : Form ν R x A) (hR : 0 < R) (hy : x ≤ y) : Form ν R y A :=
  ⟨h.scalar,h.localize.mono (div_le_div_of_nonneg_right (shell_mono hR hy) (by norm_num))⟩

theorem Form.update (h : Form ν R x A) (hz : Form ν R x Z) : Form ν R x (correct x A Z) :=
  ⟨h.scalar.sub (hz.scalar.smul _),h.localize.sub (hz.localize.smul _)⟩

theorem Form.defect_reading (h : Form ν R x A) (hν : IsFreeBoundaryState betaChi ν)
    (hx : 4 ≤ shell R x) (hV : ∀ i, Reading ν (shell R x / 2) (V i)) (i : Fin 3) :
    Reading ν (shell R x / 2) (defect R V A i) :=
  (hV i).add (((h.localize.grad hν (by linarith only [hx]) R i).smul (1/3 : ℝ)).mono
    (by linarith only [hx]))

theorem defect_curled (h : Curled (shell R x) V e) (A : Observable) :
    Curled (shell R x) (defect R V A) e := by
  have h' := h.add_grad R ((1/3 : ℝ) • A)
  rw [grad_smul] at h'
  exact h'

theorem defect_step (hR : 0 < R) (V : Fin 3 → Observable) (x : ℝ) (A Z : Observable) :
    defect R V (correct x A Z) = defect R V A - grad (shell R x) Z := by
  rw [defect,correct,grad_sub,grad_smul,smul_sub,smul_smul,defect,
    grad_rescale (shell R x) Z hR,shell,mul_div_cancel_right₀ _ hR.ne',
    show (1/3:ℝ) * (3 * exp x) = exp x by ring,add_sub_assoc]

theorem grad_defect (hR : 0 < R) (V : Fin 3 → Observable) (x : ℝ) (A : Observable) :
    grad (shell R x) A = (3 * exp x) • (defect R V A - V) := by
  rw [defect,add_sub_cancel_left,smul_smul,grad_rescale (shell R x) A hR,
    shell,mul_div_cancel_right₀ _ hR.ne',show 3 * exp x * (1/3:ℝ) = exp x by ring]

theorem prediction_zero (n : ℕ) : prediction 0 n = 0 := by
  simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 0 n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
end

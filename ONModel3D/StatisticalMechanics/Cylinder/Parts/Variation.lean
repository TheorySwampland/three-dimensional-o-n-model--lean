module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Rotation
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Projection
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Load
import Mathlib.Tactic

/-! The first and second rotations of the conditional quadratic form.
The second rotation of a load changes sign under the flip at its
differentiation site, independently of the other sign choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset Conditional.Form
open FixedCenter.Large.Sign (Blind flip flip_other)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Conditional (Moves bit bit_sq axis_flip)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}

open Conditional (mean cov continuous_mean continuous_cov continuous_score continuous_third)

variable (β : ℝ) (p : Site →+ T) (h : ℝ)

theorem changes_form_F (hd : Regular d w) (hc : c ≠ 0) (i : T) :
    Changes 0 c (Pi.single i 1) (F d w β p h)
      (fun σ => axis σ i * f d w β p h c σ i) := by
  have heq := funext fun σ : T → Spin N => F_mean d w β p h σ
  simp_rw [heq,← derivative_eq hd]
  exact (moves_value hd.symm w hc i).mean hc β p h

theorem changes_form_derivative (hd : Regular d w) (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => derivative d w β p h c σ j)
      (fun σ => second d w β p h c σ i j) := by
  intro t σ
  exact ((moves_form_drift d w hc i j).mean hc β p h t σ).add
    ((moves_value hd.symm w hc i).cov (moves_score β p h hc i j) hc β p h t σ)

theorem changes_form_load (hd : Regular d w) (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => Blocks.load β p h (f d w β p h c) σ j)
      (fun σ => D d w β p h c σ i j) := by
  simp_rw [load_eq hd]
  intro t σ
  exact (changes_bit β p h hc i j t σ).mul (changes_form_derivative β p h hd hc i j t σ)

theorem form_conditional (hd : Regular d w) (hc : c ≠ 0) (σ : T → Spin N) (i j : T) :
    Sign.expectation (action β p h)
      (fun s => residual d w β p h s * D d w β p h c s i j) σ =
    C d w β p h σ i * D d w β p h c σ i j := by
  have hb : Blind 0 (fun s => Blocks.load β p h (f d w β p h c) s j) := fun ε s =>
    congrArg₂ (· * ·) (Sign.blind_field j ε s) (blind_f d w β p h j hc ε s)
  rw [project_derivative hc hb (changes_form_load β p h hd hc i j)]
  simp only [residual_flip,F_mean,sub_mul,Conditional.mean_sub,Conditional.mean_mul,C,cov]

omit [AddCommGroup T] in
theorem continuous_form_dDrift (d : T → T → ℝ) (w : T → ℝ) (c : Fin N) (i j : T)
    (ε : T → ℤˣ) :
    Continuous fun σ => dDrift d w c i j σ ε := by
  have hs := continuous_along d c j
  have ht := continuous_total (N := N) d w j ε
  unfold dDrift axis
  fun_prop

theorem continuous_form_second (d : T → T → ℝ) (w : T → ℝ) (c : Fin N) (i j : T) :
    Continuous fun σ => second d w β p h c σ i j := by
  have ha : Continuous (action (N := N) β p h) := Sign.continuous_action
  have hi := continuous_score β p h c i
  have hj := continuous_score β p h c j
  exact ((continuous_mean ha (continuous_form_dDrift d w c i j)).add
    (continuous_cov ha (continuous_drift d w c j) hi)).add
    (((continuous_cov ha (continuous_drift d w c i) hj).add
      (continuous_cov ha (continuous_sample d w) (continuous_dScore β p h c i j))).add
        (continuous_third ha (continuous_sample d w) hj hi))

theorem continuous_form_D (d : T → T → ℝ) (w : T → ℝ) (c : Fin N) (i j : T) :
    Continuous fun σ => D d w β p h c σ i j := by
  have ha : Continuous (action (N := N) β p h) := Sign.continuous_action
  have hb (ε) : Continuous (fun _ : T → Spin N => bit j ε) := continuous_const
  exact ((continuous_cov ha hb (continuous_score β p h c i)).mul
    (continuous_derivative d w β p h c j)).add
      ((continuous_mean ha hb).mul (continuous_form_second β p h d w c i j))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end

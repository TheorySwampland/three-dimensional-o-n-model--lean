module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Derivative
import Mathlib.Tactic

/-! Project the product with any local rotation derivative of a blind
reading. The signed conditional covariance appears without dividing by
the hidden spin. Then specialize to the differentiated block load. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Conditional
open Sign (axis action)
open FixedCenter.Large.Sign (Blind flip)
open LayerBridge.Capacity (Changes)

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+} {c : Fin N}

theorem project_derivative {X U : (T → Spin N) → ℝ} {i : T} (hc : c ≠ 0)
    (hb : Blind 0 X) (hx : Changes 0 c (Pi.single i 1) X U)
    (H W : (T → Spin N) → ℝ) (σ : T → Spin N) :
    Sign.expectation H (fun s => W s * U s) σ =
      mean H σ (fun ε => W (flip 0 ε σ) * bit i ε) * U σ := by
  rw [expectation_eq,← mean_right]
  simp only [derivative_flip hc hb hx,mul_assoc]

variable [AddCommGroup T] (β : ℝ) (p : Site →+ T) (h : ℝ)

theorem conditional (hc : c ≠ 0) (σ : T → Spin N) (i j : T) :
    Sign.expectation (action β p h) (fun s => Blocks.residual β p h s * D β p h c s i j) σ =
      C β p h σ i * D β p h c σ i j := by
  have hb : Blind 0 (fun s => Blocks.load β p h (f β p h c) s j) := fun ε s =>
    congrArg₂ (· * ·) (Sign.blind_field j ε s) (blind_f β p h j hc ε s)
  simpa only [residual_flip,C,sample] using project_derivative hc hb (changes_load β p h hc i j)
    (action β p h) (Blocks.residual β p h) σ

theorem continuous_dScore (c : Fin N) (i j : T) (ε : T → ℤˣ) :
    Continuous fun σ => dScore β p h c i j σ ε := by
  have hs := continuous_source (N := N) β p h j ε
  unfold dScore axis
  fun_prop

omit [AddCommGroup T] in
theorem continuous_dDrift (c : Fin N) (i j : T) (ε : T → ℤˣ) :
    Continuous fun σ => dDrift c i j σ ε := by
  have hs := continuous_along (I := T) c
  have ht := continuous_total (N := N) ε
  unfold dDrift axis
  fun_prop

theorem continuous_second (c : Fin N) (i j : T) :
    Continuous fun σ => second β p h c σ i j := by
  have ha : Continuous (action (N := N) β p h) := Sign.continuous_action
  have hi := continuous_score β p h c i
  have hj := continuous_score β p h c j
  exact ((continuous_mean ha (continuous_dDrift c i j)).add
    (continuous_cov ha (continuous_drift c j) hi)).add
    (((continuous_cov ha (continuous_drift c i) hj).add
      (continuous_cov ha continuous_sample (continuous_dScore β p h c i j))).add
        (continuous_third ha continuous_sample hj hi))

theorem continuous_D (c : Fin N) (i j : T) :
    Continuous fun σ => D β p h c σ i j := by
  have ha : Continuous (action (N := N) β p h) := Sign.continuous_action
  have hb (ε) : Continuous (fun _ : T → Spin N => bit j ε) := continuous_const
  exact ((continuous_cov ha hb (continuous_score β p h c i)).mul
    (continuous_derivative β p h c j)).add
      ((continuous_mean ha hb).mul (continuous_second β p h c i j))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end

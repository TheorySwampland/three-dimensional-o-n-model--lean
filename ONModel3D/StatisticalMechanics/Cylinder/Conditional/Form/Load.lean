module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Blind
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Toggle
import Mathlib.Tactic

/-! A sign elimination in the explicit drift and in its posterior
covariance identifies the continuous divided derivative with the
actual angular derivative everywhere on the sphere. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

theorem mean_drift (d : T → T → ℝ) (w : T → ℝ) (β : ℝ) (p : Site →+ T)
    (h : ℝ) (c : Fin N) (i : T) (σ : T → Spin N) :
    mean (action β p h) σ (drift d w c i σ) =
      axis σ i * mean (action β p h) σ (direct d w β p h c i σ) := by
  have he (ε : T → ℤˣ) : bit i ε * total d w i σ ε =
      2 * d i i * axis σ i + bit i ε * rest d w i σ ε := by
    rw [rest,val,mul_sub,
      show bit i ε * (2 * d i i * (bit i ε * axis σ i)) =
        bit i ε ^ 2 * (2 * d i i * axis σ i) by ring,bit_sq]
    ring
  unfold drift direct
  simp only [he,mean_mul,mean_sub,mean_add,mean_const]
  rw [mean_bit β p h i σ (change_rest d w i σ)]
  ring

theorem cov_raw (hd : Regular d w) (β : ℝ) (p : Site →+ T) (h : ℝ)
    (i : T) (σ : T → Spin N) :
    cov (action β p h) σ (sample d w σ) (raw β p h i σ) =
      axis σ i * (cov (action β p h) σ (reduced d w i σ) (weight β p h i σ) +
        cov (action β p h) σ (cross d w i σ) (raw β p h i σ)) := by
  have he : sample d w σ = fun ε => reduced d w i σ ε + axis σ i * cross d w i σ ε :=
    funext fun ε => by rw [reduced,sub_add_cancel]
  rw [he,cov_add,cov_mul,mul_add]
  exact congrArg (· + _) (cov_bit β p h i σ (change_reduced hd i σ))

theorem derivative_eq (hd : Regular d w) (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (σ : T → Spin N) (i : T) :
    derivative d w β p h c σ i = axis σ i * f d w β p h c σ i := by
  have he : score β p h c i σ = fun ε => -(σ i).val c * raw β p h i σ ε := rfl
  rw [derivative,mean_drift,he,cov_comm,cov_mul,cov_comm,cov_raw hd,f]
  ring

theorem load_eq (hd : Regular d w) (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)
    (σ : T → Spin N) (i : T) :
    Blocks.load β p h (f d w β p h c) σ i =
      mean (action β p h) σ (bit i) * derivative d w β p h c σ i := by
  rw [Blocks.load,← Sign.expectation_axis,expectation_eq,derivative_eq hd,← mul_assoc]
  exact congrArg (· * _) (mean_right (action β p h) σ (bit i) (axis σ i))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the magnetic unit over the interior half of a visit.
Only the coefficient at the original time needs to be calibrated.
The loss can be made an arbitrarily small power of length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

variable {x : Sample} {q C N δ : ℝ} {j : ℝ → ℝ}

open Rigid.Special.Source.Insertion (drift codim_hasDerivAt)

theorem codim_shift (hν : IsFreeBoundaryState betaChi ν) (hx : Sample.Valid E x)
    (hr : x.ν ≤ q) (he : Slow E.β q x.L) (hN : 0 ≤ N)
    (hd : N ≤ x.depth) (hm : 2*(N+2) ≤ atStep E x)
    (hC : 0 < C)
    (ha : ∀ y : Sample, Sample.Valid E y → N ≤ y.depth → y.ν ≤ x.ν →
      Calibrated ν V X bump y (C * Sample.size E y)) (hs : |s| ≤ atStep E x/2) :
    |codim ν (x.j+s) - codim ν x.j| ≤
      C * (exp (q*(|s|+1)) * Sample.size E x) * |s| := by
  let S := Icc ((x.j:ℝ)-|s|) ((x.j:ℝ)+|s|)
  have h₁ : (x.j:ℝ) ∈ S := ⟨sub_le_self _ (abs_nonneg _),le_add_of_nonneg_right (abs_nonneg _)⟩
  have h₂ : (x.j:ℝ)+s ∈ S :=
    ⟨by linarith only [neg_le_abs s],by linarith only [le_abs_self s]⟩
  have h₃ (t : ℝ) (ht : t ∈ S) : ‖drift ν t‖ ≤ C * (exp (q*(|s|+1)) * Sample.size E x) := by
    have hu : |t-x.j| ≤ |s| := abs_le.mpr
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hz := shifted_derivative hx hr he hN hd hm hC ha (hu.trans hs)
    rw [add_comm (x.j:ℝ),sub_add_cancel] at hz
    rw [Real.norm_eq_abs]
    exact hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl)
        (hx.1.1.le.trans hr))) hx.size_pos.le) hC.le)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (codim_hasDerivAt hν t).hasDerivWithinAt) h₃ h₁ h₂
  rwa [add_sub_cancel_left,Real.norm_eq_abs,Real.norm_eq_abs] at h

theorem coefficient_shift (hν : IsFreeBoundaryState betaChi ν) (hx : Sample.Valid E x)
    (hr : x.ν ≤ q) (he : Slow E.β q x.L) (hN : 0 ≤ N)
    (hd : N ≤ x.depth) (hm : 2*(N+2) ≤ atStep E x)
    (hC : 0 < C)
    (ha : ∀ y : Sample, Sample.Valid E y → N ≤ y.depth → y.ν ≤ x.ν →
      Calibrated ν V X bump y (C * Sample.size E y)) (hs : |s| ≤ atStep E x/2) (ρ : ℝ) :
    |(atSample ν V X x ρ).coefficient 1 s| ≤
      C * (1 + exp q/q) * Sample.size E x * exp (2*q*|s|) := by
  have hq := hx.1.1.trans_le hr
  have hd' := codim_shift hν hx hr he hN hd hm hC ha hs
  have h₀ := (ha x hx hd le_rfl 0 (by simp)).1 ρ
  let G := atSample ν V X x ρ
  have heq : G.coefficient 1 s =
      G.coefficient 1 0 + (codim ν (x.j+s) - codim ν x.j) := by
    simp only [coefficient,G,atSample,add_zero]
    ring
  have hu : |s| ≤ exp (q*|s|)/q := (le_div_iff₀ hq).mpr
    (by linarith only [add_one_le_exp (q*|s|)])
  have h₁ := hx.size_pos
  have h₂ := mul_le_mul_of_nonneg_left (one_le_exp (by positivity : 0 ≤ 2*q*|s|))
    (mul_nonneg hC.le h₁.le)
  rw [mul_one] at h₂
  have h₃ := hd'.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add (h₀.trans h₂) h₃).trans_eq ?_)
  rw [show 2*q*|s| = q*|s|+q*|s| by ring,exp_add,mul_add q,exp_add,mul_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

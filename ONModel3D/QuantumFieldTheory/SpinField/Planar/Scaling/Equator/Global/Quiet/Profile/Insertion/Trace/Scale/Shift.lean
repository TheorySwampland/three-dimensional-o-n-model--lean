module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison rate can be fixed in advance, even as the
sample rate tends to zero. Recenter at the preceding integer
step and retain the original endpoints of the visit. -/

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

theorem amplitude_shift (hx : Sample.Valid E x) (hr : x.ν ≤ q)
    (he : Slow E.β q x.L) {s t : ℝ} (hs : x.L ≤ s) (ht : x.L ≤ t) :
    Peak.amplitude b t₀ E.β x.ν x.L x.R s ≤
      exp (q*|s-t|) * Peak.amplitude b t₀ E.β x.ν x.L x.R t := by
  have hw : Peak.weight q s t ≤ Peak.weight x.ν s t :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg _))
  have hb : Peak.weight x.ν s t * boundary x.ν x.L x.R s ≤ boundary x.ν x.L x.R t := by
    rw [Peak.weight,boundary,boundary,← exp_add,exp_le_exp,← mul_add]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hx.1.1.le)
    rcases le_total (s - x.L) (x.R - s) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith only [neg_le_abs (s-t)])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith only [le_abs_self (s-t)])
  have hu : Peak.weight q s t * Peak.amplitude b t₀ E.β x.ν x.L x.R s ≤
      Peak.amplitude b t₀ E.β x.ν x.L x.R t := by
    rw [Peak.amplitude,Peak.amplitude,sigma,sigma,mul_add,mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right hw
      (Selection.Speed.exponential_nonneg hx.1.1.le E.nonneg E.bound _)).trans
      (weight_exponential hx.1.1.le E.nonneg E.bound s t))
      (add_le_add (he _ hs _ ht) ((mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans hb))
  rw [Peak.weight,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hu
  exact hu

theorem shift_step (hx : Sample.Valid E x) (hN : 0 ≤ N)
    (hd : N ≤ x.depth) (hm : 2*(N+2) ≤ atStep E x) (hs : |s| ≤ atStep E x/2) :
    ∃ n : ℕ, N ≤ ({x with j := n} : Sample).depth ∧
      |((x.j:ℝ)+s)-n| ≤ 1 ∧ |(n:ℝ)-x.j| ≤ |s|+1 := by
  have hL := hd.trans (min_le_left ..)
  have h₁ : atStep E x ≤ (x.j:ℝ)-x.L := (min_le_right ..).trans (min_le_left ..)
  have h₂ : atStep E x ≤ x.R-x.j := (min_le_right ..).trans (min_le_right ..)
  have h₃ : 0 ≤ (x.j:ℝ)+s :=
    by linarith only [hx.2.2.1,hN,h₁,hm,(abs_le.mp hs).1]
  let n := ⌊(x.j:ℝ)+s⌋₊
  have h₄ : (n:ℝ) ≤ (x.j:ℝ)+s := Nat.floor_le h₃
  have h₅ : (x.j:ℝ)+s < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,le_min hL (le_min ?_ ?_),abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · change N ≤ (n:ℝ)-x.L
    linarith only [h₁,hm,h₅,(abs_le.mp hs).1]
  · change N ≤ x.R-((n+1:ℕ):ℝ)
    push_cast
    linarith only [h₂,hm,h₄,(abs_le.mp hs).2]
  · linarith only [h₄]
  · linarith only [h₅]
  · linarith only [h₅,neg_le_abs s]
  · linarith only [h₄,le_abs_self s]

theorem shifted_derivative (hx : Sample.Valid E x) (hr : x.ν ≤ q)
    (he : Slow E.β q x.L) (hN : 0 ≤ N) (hd : N ≤ x.depth) (hm : 2*(N+2) ≤ atStep E x)
    (hC : 0 < C)
    (ha : ∀ y : Sample, Sample.Valid E y → N ≤ y.depth → y.ν ≤ x.ν →
      Calibrated ν V X j y (C * Sample.size E y)) (hs : |s| ≤ atStep E x/2) :
    |smooth ν (deriv (deriv j)) (x.j+s) / 2| ≤
      C * (exp (q*(|s|+1)) * Sample.size E x) := by
  obtain ⟨n,hn,hu,ht⟩ := shift_step hx hN hd hm hs
  let y : Sample := {x with j := n}
  have hy := (ha y hx hn le_rfl _ hu).2
  change |smooth ν (deriv (deriv j)) ((n:ℝ)+(((x.j:ℝ)+s)-n)) / 2| ≤ _ at hy
  rw [add_comm (n:ℝ),sub_add_cancel] at hy
  have h₁ : x.L ≤ (n:ℝ) :=
    sub_nonneg.mp (hN.trans (hn.trans ((min_le_right ..).trans (min_le_left ..))))
  have h₂ : x.L ≤ (x.j:ℝ) :=
    sub_nonneg.mp (hN.trans (hd.trans ((min_le_right ..).trans (min_le_left ..))))
  have h₃ : 0 ≤ q := hx.1.1.le.trans hr
  exact hy.trans (mul_le_mul_of_nonneg_left ((amplitude_shift hx hr he h₁ h₂).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht h₃))
      hx.size_pos.le)) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

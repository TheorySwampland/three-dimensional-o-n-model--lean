module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Marked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final change of aperture uses a fixed observation ball. Its Hölder
gain pays both the source volume and the cost of moving the marked cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

namespace Record

variable {a : Record ν B κ} (h : Reserve s a.c κ a.p a.Λ.σ)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i)
    (Y : ℕ → Observable) (V : ℕ → Fin 3 → Observable) (U : ℕ → Raw)
include h ht

variable {α ξ : ℕ → ℝ}

omit h ht in
theorem fee_rate (a : Record ν B κ) (s : Scales) :
    Pay s.deep s.e (fun i =>
      Insertion.Short.fee a.Λ.P a.Λ.T κ.cost a.Λ.K (s.size i) a.Λ.σ) := by
  obtain ⟨C,hC,hc⟩ := uniform_fee a.Λ
  refine ⟨C,hC,?_⟩
  filter_upwards [s.large.eventually_ge_atTop 0] with i hi
  have hp : 1 ≤ s.size i := one_le_exp (mul_nonneg s.positive.le hi)
  exact hc _ hp _ (abs_of_nonneg (zero_le_one.trans hp)).le

omit h ht in
theorem residual (a : Record ν B κ) (s : Scales) (ha : Pay s.deep 0 α)
    (hx : ∀ᶠ i in atTop, ξ i ∈ Icc (0:ℝ) 1) :
    Pay s.deep 0 (fun i =>
      Insertion.Short.residual a.Λ.T (α i) (ξ i) (κ.c*s.deep i) (1/8)) := by
  have h₁ : Pay s.deep 0 (fun i => (1/8:ℝ)^(-(ξ i + a.Λ.T.β))) := by
    refine ⟨(1/8:ℝ)^(-(1+a.Λ.T.β)),by positivity,?_⟩
    filter_upwards [hx] with i hi
    rw [zero_mul,exp_zero,mul_one,abs_of_pos (by positivity)]
    exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hi.2])
  have h₂ : Pay s.deep 0 (fun i => exp (-(κ.c*s.deep i/8))) := by
    refine ⟨1,one_pos,?_⟩
    filter_upwards [s.large.eventually_ge_atTop 0] with i hi
    rw [zero_mul,exp_zero,one_mul,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg κ.rate.le hi) (by norm_num)))
  exact ((ha.mul h₁).weaken s.large (by norm_num)).add h₂

omit ht in
theorem shortening (ha : Pay s.deep 0 α) (hx : ∀ᶠ i in atTop, ξ i ∈ Icc (0:ℝ) 1) :
    Pay s.deep (-(2*s.e)) (fun i => switchCost a.Λ.P a.Λ.T κ.cost (α i) a.Λ.K
      (κ.c*s.deep i) (ξ i) a.Λ.σ (s.size i) (s.hole i)) := by
  have hv := (((s.size_rate.pay.add (s.fixed_rate 1)).pow 3).left (27*9^3))
  have hh := ((s.hole_rate.div_const (by norm_num : (0:ℝ)<1/8)).rpow (a.Λ.σ/2)).pay
  have he := ((fee_rate a s).mul (residual a s ha hx)).mul hh
  refine (hv.mul he).weaken s.large ?_
  norm_num
  linarith only [s.positive,h.shrink]

theorem plain (ha : Pay s.deep 0 α) (hx : ∀ᶠ i in atTop, ξ i ∈ Icc (0:ℝ) 1) :
    ∀ᶠ i in atTop, (a.engine s i (T i) (Y i) (V i) (U i)).denominatorCost +
      switchCost a.Λ.P a.Λ.T κ.cost (α i) a.Λ.K (κ.c*s.deep i) (ξ i) a.Λ.σ
        (s.size i) (s.hole i) ≤ 1/s.size i :=
  s.endgame (((denominator h ht Y V U).weaken s.large
    (by linarith only [s.positive,s.target])).add (shortening h ha hx))

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

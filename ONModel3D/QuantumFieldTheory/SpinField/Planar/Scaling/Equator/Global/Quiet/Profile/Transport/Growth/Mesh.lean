module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancel one inverse mesh factor against the centered difference operator.
The two mesh numerators have already been estimated on the same shell. -/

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

def cellTerm (P : Pricing ν B) (u D J A t : ℝ) :=
  exp t * motionCost D *
    (P.A*(J/(u/128)^3)*(((4*(A/u*(1/exp t)))^2+(4*(A/u*(1/exp t)))^2)*(P.C+P.C)))

theorem cell_eq (P : Pricing ν B) (u D J A t : ℝ) :
    cellTerm P u D J A t = exp (-t)*motionCost D*
      (P.A*(J/(u/128)^3)*(((4*(A/u))^2+(4*(A/u))^2)*(P.C+P.C))) := by
  rw [cellTerm,exp_neg]
  have he := (exp_pos t).ne'
  field_simp

theorem mesh (s : Scales) (hd : Pay s.deep (32*s.w) D) (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i)
    (P : Pricing ν B) (J A : ℝ) :
    Pay s.deep (-(512*s.w)) (fun i => cellTerm P (s.small i) (D i) J A (T i)) := by
  have he : Pay s.deep (-(16*s.b)) (fun i => exp (-T i)) := by
    refine ⟨1,one_pos,ht.mono fun i hi => ?_⟩
    rw [abs_of_pos (exp_pos _),one_mul,neg_mul]
    exact exp_le_exp.mpr (neg_le_neg hi)
  have hu := s.small_rate
  have hb := (hu.div_const (by norm_num : (0:ℝ)<128)).pow 3
  have hx := ((fixed s.deep J).div hb).left P.A
  have hy := (((fixed s.deep A).div hu).left 4).pow 2
  have hh := (he.mul (motion s hd)).mul (hx.mul ((hy.add hy).right (P.C+P.C)))
  refine (hh.weaken s.large ?_).change (.of_forall fun i => cell_eq ..)
  norm_num
  linarith only [s.mesh,s.w_pos]

theorem ward (h : Reserve s c κ p σ) (hd : Pay s.deep (32*s.w) D)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i) (hn : Pay s.deep (100*s.w) N)
    (g : Gauge ν B) (L C J A H : ℝ) (hc : 0 < K) :
    Pay s.deep (-s.w) (fun i =>
      wardCost g c (s.small i) (s.small i^2) (K*s.small i) (s.region i)
        L (C*exp (-(κ.c*s.deep i/2))) J A H (κ.cost*exp (-(κ.c*s.deep i)))
        (D i) (N i) (s.window i) (T i)) := by
  have h₁ := (hn.mul (local_fee h hd g L C J H hc)).mul
    (((hd.add (s.fix 1 (by linarith only [s.w_pos]))).left 2).pow 3)
  have hv := (s.window_rate.pay.pow 3).left (27*9^3)
  have h₂ := ((hv.mul (hn.mul (mesh s hd ht g.price J A))).left 3).left 3
  have he := ((negative s.deep κ.c).pay.left κ.cost).left g.price.A
  have h₃ := (hv.mul ((((s.window_rate.pay.left 9).pow 2).left 10).mul (hn.mul he))).left 3
  refine Pay.add (Pay.add (h₁.weaken s.large ?_) (h₂.weaken s.large ?_)) (h₃.weaken s.large ?_)
  all_goals norm_num; linarith only [s.mesh,s.w_pos,h.primitive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

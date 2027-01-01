module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Growth.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Sum.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local changes of the point aperture cost powers of the smallest radius.
At this stage both the observation cost and the derivatives of a punctured
test may grow substantially faster than its actual support. -/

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

variable (s : Scales)

theorem motion (h : Pay s.deep (32*s.w) D) :
    Pay s.deep (64*s.w) (fun i => motionCost (D i)) := by
  have he := h.add (s.fix 36 (by linarith only [s.w_pos]))
  have hp := (he.pow 2).left 10
  refine hp.weaken s.large ?_
  norm_num
  linarith only

theorem blank (h : Factor s.deep x f) (hx : -(32*s.w) ≤ x)
    (B K : ℝ) :
    Pay s.deep (32*s.w) (fun i => blankBound B (s.size i) K (f i)) := by
  have he := s.size_rate.pay.weaken s.large (by linarith only [s.first,s.second,s.w_pos] :
    s.e ≤ 32*s.w)
  have hp := ((fixed s.deep K).div h).left B
  exact he.add (hp.weaken s.large (by linarith only [hx]))

theorem contact (h : Pay s.deep (32*s.w) D) (B H L : ℝ) :
    Pay s.deep (96*s.w) (fun i => contactBound B (D i) H L (motionCost (D i))) := by
  have ht := motion s h
  have h₁ := (ht.right (B*(L+(3+H)))).weaken s.large (by linarith only [s.w_pos] :
    64*s.w ≤ 96*s.w)
  have h₂ := (ht.mul (h.right (L+(3+H)))).weaken s.large (by linarith only :
    64*s.w+32*s.w ≤ 96*s.w)
  have h₃ := (ht.mul ((h.left H).left B)).weaken s.large (by linarith only :
    64*s.w+32*s.w ≤ 96*s.w)
  exact (h₁.add h₂).add h₃

theorem correction (h : Pay s.deep (32*s.w) D) (g : Gauge ν B) (H L : ℝ) :
    Pay s.deep (-(512*s.w))
      (fun i => counterFee g (D i) H L (motionCost (D i)) (s.small i^2) (s.small i)) := by
  have hc := contact s h B H L
  have hu := s.small_rate
  have h₁ := (hc.mul (hu.pow 2).pay).mul ((hu.rpow (-(3/4))).pay.left g.cost)
  have h₂ := hc.mul ((hu.rpow (1/4)).pay.left (2*pointFee g))
  refine (h₁.weaken s.large ?_).add (h₂.weaken s.large ?_)
  all_goals norm_num; linarith only [s.mesh,s.w_pos]

theorem opening (g : Gauge ν B) (L : ℝ) (hc : 0 < K) :
    Pay s.deep (3/2*s.b) (fun i => Mask.openingPrice g L (s.small i/128) (K*s.small i)) := by
  have hb := s.small_rate.div_const (by norm_num : (0:ℝ)<128)
  have hr := (s.small_rate.left hc).left (by norm_num : (0:ℝ)<8)
  have hp := ((fixed s.deep L).div (hb.pow 3)).left g.price.A
  have h₁ := hp.mul ((hb.rpow (3/2)).pay.left g.cost)
  have h₂ := ((((hb.rpow (-(3/4))).pay.left g.price.K).left g.price.A).mul hp).mul
    ((hr.rpow (9/4)).pay.right g.price.C)
  refine (h₁.weaken s.large ?_).add (h₂.weaken s.large ?_)
  all_goals norm_num; linarith only

theorem layers (h : Pay s.deep (32*s.w) D) (g : Gauge ν B) (L A : ℝ) (hc : 0 < K) :
    Pay s.deep (-(512*s.w)) (fun i =>
      Mask.layerCost g A L (motionCost (D i)) (s.small i) (K*s.small i)) := by
  have hv := (((s.small_rate.pow 3).pay.left Count.volumeCost).mul
    (((motion s h).div s.small_rate).left A)).mul (opening s g L hc)
  refine hv.weaken s.large ?_
  norm_num
  linarith only [s.mesh,s.w_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end

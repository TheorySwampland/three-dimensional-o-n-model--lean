module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Outer.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lattice calibration at any larger comparison hole. All
three divergence readings use the same primitive, smoothed grid,
physical unit and two cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (Growth)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Selection.Speed (spacing)
open Rigid.Special.Source.Reference (threshold)
open Rigid.Special.Source.Reference renaming spread → spanBound

variable {F : Frame} {T : Rate F.ν} {B K D G α ξ C H r a x y s v M b P : ℝ}
    {U : ℝ → Raw} {m : ℕ}

def totalCost (F : Frame) (T : Rate F.ν) (B C D K G H P : ℝ) :=
  P + |F.traceConstant T B C D K H| + |Translation.velocityCost F T B C D K G|

theorem combine (p : WindowPrice F.ν K) (g : Growth F.ν α G)
    (hD : 0 < D) (hc : Gap.Compact.ProductControl F.ν D) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (ht : threshold 64 (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (hy : 0 ≤ y) (hx : 16*y ≤ x) (hξ : Selection.Speed.error ξ F.t ≤ exp (-y))
    (hL : spanBound B + 32 ≤ exp y) (hu : 4*exp (-y) ≤ traceRadius (-B))
    (h : F.Chain T C a r x (exp (-y)) b) (hb : exp (-y) ≤ b) (hb' : b ≤ 1)
    (hm : 64*(T.E.c:ℝ)*b ≤ traceRadius (-B)) (hr : r ≤ T.E.α/2)
    (hf : Count.Local F.ν T.E.α (4096*Count.inner (exp F.t) (exp (-y))) (F.flux (exp (-y))) H)
    (hU : Construction.Mesh.Local F.ν (U F.t) m M) (hV : F.V = vector (spacing F.t) (U F.t))
    (hV' : ∀ j, IsBoundedObservable (F.V j))
    (he : Translation.Tested g.free U ξ (traceRadius (-B)) (spanBound B) F.t)
    (ho : |F.traceRatio (F.tracePoint s v) (F.flux (exp y))| ≤ P * exp (-(T.E.α*y))) :
    |F.traceError (exp y) b (F.tracePoint s v) + Axial.slope F.ν (width (F.t+s-v))/2| ≤
      F.totalCost T B C D K G H P * (a*b^(T.E.α/2)+exp (-(T.E.α*y))) := by
  have hp := exp_pos (-y)
  have hh := h _ ⟨le_rfl,hb⟩ _ ⟨le_rfl,by linarith only [hp]⟩
  have hv₁ := Translation.slope_price p g hD hc ht hs hv hy hx hξ
    (by linarith only [hb,hb',hL] : spanBound B + 4*exp (-y) ≤ exp y) hu hh hU hV hV' he
  have hw := p.uniform rfl ht hs hv h hp hb hm hr
    (exp_le_exp.mpr (by linarith only [hx,hy])) hD hc hf
    (by linarith only [hb',hL] : spanBound B + 32*b ≤ exp y) ho
  have hx' := (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 64*(T.E.c:ℝ))).trans hm
  have hv₂ := tracePrice_le (F := F) (K := K) hh.cost hD hH hh.size hy hx
    (hp.trans_le hb) hb' hh.prepared.room hx'
  let E := exp (-(T.E.α*y))
  let X := a*b^(T.E.α/2)+E
  have h₀ : E ≤ X := le_add_of_nonneg_left (mul_nonneg hh.size (rpow_nonneg (hp.le.trans hb) _))
  have hx₀ : 0 ≤ X := (exp_pos _).le.trans h₀
  have h₁ := hw.trans (add_le_add (mul_le_mul_of_nonneg_left h₀ hP)
    (hv₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx₀)))
  have h₂ := hv₁.trans (mul_le_mul (le_abs_self _) h₀ (exp_pos _).le (abs_nonneg _))
  have h₃ := (abs_nonneg _).trans h₂
  have hc' : F.totalCost T B C D K G H P * X =
      (P*X + |F.traceConstant T B C D K H| * X) + |Translation.velocityCost F T B C D K G| * X := by
    rw [totalCost,add_mul,add_mul]
  rw [← show X = a*b^(T.E.α/2)+exp (-(T.E.α*y)) from rfl,hc']
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,h₃],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,h₃]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end

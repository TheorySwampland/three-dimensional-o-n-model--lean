module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the true report velocity into the logarithmic slope
of the rounded magnetic axis. The remaining price of the constant
velocity is uniform in the bounded interval of logarithmic shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State Growth)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Selection.Speed (spacing)
open Rigid.Special.Source.Reference (threshold site_norm)
open Rigid.Special.Source.Reference renaming spread → spanBound, site → axialSite

variable {F : Frame} {T : Rate F.ν} {B K D G α ξ C r a x y s v M : ℝ}
    {U : ℝ → Raw} {m : ℕ}

def velocityCost (F : Frame) (T : Rate F.ν) (B C D K G : ℝ) :=
  6*(27*9^3)*D^3*T.E.B^2*(traceBudget K B 1 * 64^2)*C*(24*spanBound B) +
    2*G*(G*(2*spanBound B))^2

private theorem residual (hy : 0 ≤ y) (hx : 16*y ≤ x) (hC : 0 ≤ C) (hD : 0 < D)
    (hG : 0 < G) (hξ : Selection.Speed.error ξ F.t ≤ exp (-y)) :
    6*(27*9^3)*D^3*T.E.B^2*(traceBudget K B (exp (-y)/64))*(C*exp (-x))*
      (24*spanBound B)*(exp y)^3 + 2*G*(G*(2*spanBound B))^2 * Selection.Speed.error ξ F.t ≤
      velocityCost F T B C D K G * exp (-(T.E.α*y)) := by
  have hh := mul_le_mul_of_nonneg_right T.E.test.small hy
  have h₁ : exp (-x)/(exp (-y))^2*(exp y)^3 ≤ exp (-(T.E.α*y)) := by
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_sub,← exp_add]
    push_cast
    exact exp_le_exp.mpr (by linarith only [hy,hx,hh])
  have h₂ := hξ.trans (exp_le_exp.mpr (by linarith only [hy,hh] : -y ≤ -(T.E.α*y)))
  have ht := T.E.positive
  have ha := traceBudget_nonneg K B 1
  have hb := Rigid.Special.Source.Reference.spread_pos B
  rw [traceBudget_inner (exp_pos _),velocityCost,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₁ (by positivity))

theorem slope_price (p : WindowPrice F.ν K) (g : Growth F.ν α G)
    (hD : 0 < D) (hc : Gap.Compact.ProductControl F.ν D)
    (ht : threshold 64 (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (hy : 0 ≤ y) (hx : 16*y ≤ x) (hξ : Selection.Speed.error ξ F.t ≤ exp (-y))
    (hL : spanBound B + 4*exp (-y) ≤ exp y) (hu : 4*exp (-y) ≤ traceRadius (-B))
    (h : F.Transition T (exp (-y)) (exp (-y)) C a r x)
    (hU : Construction.Mesh.Local F.ν (U F.t) m M) (hV : F.V = vector (spacing F.t) (U F.t))
    (hV' : ∀ j, IsBoundedObservable (F.V j))
    (he : Tested g.free U ξ (traceRadius (-B)) (spanBound B) F.t) :
    |F.traceVelocity (exp (-y)) (F.tracePoint s v) - Axial.slope F.ν (width (F.t+s-v))| ≤
      velocityCost F T B C D K G * exp (-(T.E.α*y)) := by
  have hR := h.prepared.room
  obtain ⟨hi,hl,hw⟩ := p.interval rfl ht hs hv (show 0 < exp (-y)/64 by positivity)
    (by linarith only [hu,exp_pos (-y)] : exp (-y)/64 ≤ traceRadius (-B))
    (by linarith only [hR])
  let w := F.tracePoint s v
  obtain ⟨W,Z,hr,hz,hW,hg⟩ := he (F := F) rfl (w := w)
    (by linarith only [hl,traceRadius_pos (-B)]) hw hu (one_le_exp hy) (by linarith only [hL,exp_pos (-y)] : spanBound B ≤ exp y)
  let k := width (F.t+s-v)
  have hk : (k:ℝ) ≤ spanBound B*exp F.t := by
    rw [position_norm,div_le_iff₀ (exp_pos _)] at hw
    change ‖axialSite k‖ ≤ _ at hw
    rwa [site_norm] at hw
  have hb : 1 ≤ spanBound B := le_add_of_nonneg_left (exp_pos _).le
  have h₁ := normalized_error g h.time hb hk (width_pos _) hg
  have h₂ := error T.E hD hc h.prepared hi (traceBudget_nonneg ..)
    (by linarith only [hl,hu,exp_pos (-y)]) (by linarith only [hw,hL]) hU hV hV' hr hz hW
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans
    (residual hy hx h.cost hD g.constant_pos hξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end

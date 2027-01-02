module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Parity

/-! The internal action also commutes with the derivative at every
interior fixed point of the sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
variable {f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E}
    {s : Step M E U n b ha k c D B p δ R Z H L C}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
open Filter
open scoped Topology

namespace Parity

variable [CompleteSpace E] (h : Parity s f)

include h in
theorem tangent (x : Body (n*b) ha (W₀)) (hx : ‖x‖ ≤ R)
    (he : s.x.sign x = x) (z : Body (n*b) ha (W₀)) :
    s.y.sign (s.combine.derivative x z) = s.combine.derivative x (s.x.sign z) := by
  have h₀ : ‖x‖ < R+R := hx.trans_lt (lt_add_of_pos_right _ s.q.radius)
  have hd := s.combine.regular.first x h₀.le
  have hd' := s.combine.regular.first (s.x.sign x) (by rw [he]; exact h₀.le)
  have hl := s.y.sign.hasFDerivAt.comp x hd
  have hr := hd'.comp x s.x.sign.hasFDerivAt
  rw [he] at hr
  have h₁ : s.y.sign ∘ s.combine.transfer =ᶠ[𝓝 x] s.combine.transfer ∘ s.x.sign := by
    filter_upwards [continuous_norm.continuousAt.eventually_le_const h₀] with y hy
    exact s.combine.symmetry h.symmetric hy
  exact DFunLike.congr_fun ((hl.congr_of_eventuallyEq h₁.symm).unique hr) z

include h in
theorem derivative (z : Body (n*b) ha (W₀)) :
    action n ha f (s.derivative z) = s.derivative (action (n*b) ha f z) := by
  rw [← h.inlet,← h.outlet]
  exact h.tangent 0 (by simpa using s.q.radius.le) (map_zero _) z

end Parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign
end

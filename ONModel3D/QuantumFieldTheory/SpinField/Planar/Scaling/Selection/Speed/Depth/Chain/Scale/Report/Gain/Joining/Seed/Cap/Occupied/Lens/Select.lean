module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Away
import Mathlib.Tactic.Positivity

/-! Each side can pay for its first chart change with the old
gap integral up to its occupied radius. The ordinary continuation
retains both the original state and the original frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (Same)
open QFTInfra.Foundation (Point)
open Acceleration.Start
open Real (exp)

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2}
    {r U R K C H N a P δ ε : ℝ} {g : Graph}
    {v : View F c r} {M : Spherical.Projection.Registration.Model F}
    {b : Book κ} {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}

abbrev wider (F : Frame κ) (U : ℝ) : Frame κ := {F with protect := U}

local notation "F₁" => wider F U
local notation "χ" => AddMonoidHom.id ℝ
local notation "bill₁" => Mixed.Pocket.Cost b L D (F₁) χ v.axis K C H N a P δ

def initial (F : Frame κ) (K C H N a P δ ε R : ℝ) (g : Graph) :=
  ((1+2/ε)^g.word.1 * exp (ε*count g.word.2)) *
    ((Mixed.Pocket.enough F K N C H P a δ)^g.word.1 * a^count g.word.2 *
      exp (Mixed.Pocket.charge K δ*g.gap (stretch F K*R)))

theorem initial_positive (h : bill₁) (hε : 0 < ε) (g : Graph) (R : ℝ) :
    0 < initial (F₁) K C H N a P δ ε R g := by
  have hc := zero_lt_one.trans_le (h.rate.large.trans h.base)
  have ha := h.rate.positive
  unfold initial
  positivity

set_option maxHeartbeats 1000000 in
theorem Away.select (hs : Away v M U R g) (hf : Fit F) (hu : F.protect ≤ U)
    (hd : 16*(U*F.period) ≤ M.guard) (h : bill₁) (hε : 0 < ε)
    (O : Space ℝ →ₗ[ℝ] ℝ) (ho : ∀ x y, Same L x y → O x = O y)
    {T : ℝ} (ht : 0 ≤ T)
    (he : ∀ x, Folded.Selected (F₁) g v.axis K x →
      ‖O (b.state L D F x)‖ ≤ Mixed.Terminal.fee C a x*T) :
    ‖O (g.state v.axis b L D F)‖ ≤ initial (F₁) K C H N a P δ ε R g*T := by
  have hp := hs.setup h.fit hd
  rw [← Stitch.graph_state (G := F₁) hu rfl hf b L D hp.legal]
  unfold initial
  rw [mul_assoc]
  exact Folded.select hp (hs.domain h.width_pos) h hε O ho ht (fun x hx => by
    rw [Stitch.state (G := F₁) hu rfl hf b L D hx.legal]
    exact he x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end

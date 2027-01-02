module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Local

/-! The reflected pairing is evaluated by the same printed scalar on the
union of the two charts. The cost factors into the two original sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Mixed.Magnetic.Raw (joint joint_read globalAt)

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {w : Flow.Family}
    {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {ξ : Wide} {C A Δ T : ℝ}

theorem Inside.read (h : Inside M w) (p : Grade.Raw l b ξ C A Δ)
    (hf : Fit F) (hm : M.radius*(1/8) = 1) (ht : 0 ≤ T)
    (hp : ∀ g : Graph, M.Valid g.point (1/8) Finset.univ g →
      |globalAt p M g| ≤ T*M.price (1/8) g) :
    |joint p (pole true) (pole false) equator (b.state p.L p.D F w) (b.state p.L p.D F w)| ≤
      T*(M.price (1/8) (side true w)*M.price (1/8) (side false w)) := by
  have h₁ := h.full true
  have h₂ := h.full false
  have he := joint_read p hf h₁.toPacked h₂.toPacked h.opposite (pole_norm true)
    (pole_norm false) equator_norm
    (Projection.MarkStep.Top.own h₁.internal (fun _ => rfl))
    (Projection.MarkStep.Top.own h₂.internal (fun _ => rfl))
    (h.clear_equator true) (h.clear_equator false)
  have hr (a : Bool) : (side a w).state (pole a) b p.L p.D F = b.state p.L p.D F w := by
    rw [side,Graph.ordinary _ _ _ _ _ _ (fun _ => rfl),Graph.single_place]
  rw [hr,hr] at he
  rw [he]
  exact h₁.bound h₂ h.opposite hm ht hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar
end

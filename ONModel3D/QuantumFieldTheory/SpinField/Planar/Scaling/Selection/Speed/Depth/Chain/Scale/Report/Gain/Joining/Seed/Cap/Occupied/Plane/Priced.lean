module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid

/-! Pay once for the change from measured local rows to native registered graphs, retaining the high mark multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Projection.Registration (Model)
open Slot (Mass Local point)
open Pressure.Convolution (reprice reprice_raw reprice_pull)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b s : ℝ} {M : Projection.Registration.Model F} {θ η : Wide}

structure Priced (l : Grade.Gain F o) (θ : Wide) (G : Frame κ) (b : ℝ) (M : Model F) : Prop where
  small : b < 1/2
  guard : 2*M.guard ≤ G.protect
  ratio : F.ratio.val = G.ratio.val
  period : F.period = G.period
  cost : M.cost ≤ G.cost
  allowance : ∃ η : Wide, M.mark = mark l η ∧ 32^3 * M.loss + η.val ≤ θ.val

namespace Priced

variable (h : Priced l θ G b M)

def multiplier (l : Grade.Gain F o) (θ : Wide) (M : Model F) (x : Local G b) :=
  amplify l x.val * M.price 2 (chart x.val) / Slot.price G θ.val x.val

theorem measurable_multiplier :
    Measurable (multiplier (G := G) (b := b) l θ M) := by
  have h₀ : Measurable (fun w : Network.Flow.Family => count w.2) :=
    measurable_family fun _ => measurable_count
  have h₁ : Measurable (fun x : Local G b => amplify l x.val) :=
    (measurable_from_nat (f := fun n : ℕ => l.a^n)).comp (h₀.comp measurable_subtypeVal)
  exact (h₁.mul ((M.measurable_price 2).comp
    ((Graph.measurable_single Atlas.north Atlas.north_norm).comp measurable_subtypeVal))).div
      ((Slot.measurable_price _ _).comp measurable_subtypeVal)

include h

theorem bounded (x : Local G b) : |multiplier l θ M x| ≤ premium F M.loss := by
  obtain ⟨η,hm,hη⟩ := h.allowance
  have hp := Slot.price_pos G θ.val x.val
  rw [multiplier,abs_of_pos (div_pos (mul_pos (amplify_pos _ _) (M.price_pos _ _)) hp),
    div_le_iff₀ hp]
  exact below l h.ratio h.cost hm M.loss_pos hη (Plane.small h.small h.guard x)

theorem registered (x : Local G b) : Folded.Full M (chart x.val) :=
  full h.small h.guard h.ratio h.period x

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end

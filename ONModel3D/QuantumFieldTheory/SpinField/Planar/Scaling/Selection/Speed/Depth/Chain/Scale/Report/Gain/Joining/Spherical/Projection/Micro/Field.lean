module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Dilation

/-! Changing the unit independently costs the quotient of the two dilation weights at every ordinary leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Network.Flow.Slot (Local)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

open Finset
open Mobius.Table (zoom stretch zoom_zero zoom_zoom push_X)
open Real (rpow_pos_of_pos)
open Critical.Interaction (Kernel)

variable {K : Kernel 2} {Δ : ℝ} {k : Mobius.Table.Kit κ}

theorem field (hs : 0 < s) (a : Spacing) (Δ : ℝ) (i : Item) :
    (s/a.val)^Δ • fieldAt Δ (narrow s a i).pin = stretch Δ s (fieldAt Δ i.pin) := by
  change (s/a.val)^Δ • ((a.val*i.pin.2.1.val)^Δ •
    MvPolynomial.X (i.pin.2.2,s • i.pin.1)) =
    stretch Δ s (i.pin.2.1.val^Δ • MvPolynomial.X (i.pin.2.2,i.pin.1))
  rw [stretch,map_smul,push_X,← MvPolynomial.smul_eq_C_mul,smul_smul,smul_smul,
    ← Real.mul_rpow (div_nonneg hs.le a.property.le) (mul_nonneg a.property.le i.pin.2.1.property.le),
    ← mul_assoc,div_mul_cancel₀ _ a.property.ne',Real.mul_rpow hs.le i.pin.2.1.property.le,
    mul_comm (s^Δ)]

theorem fields (hs : 0 < s) (a : Spacing) (Δ : ℝ) (w : Family) (hw : Plain w) :
    ((s/a.val)^Δ)^w.1 • allLegs (fieldAt Δ) (shrink s a w) =
      stretch Δ s (allLegs (fieldAt Δ) w) := by
  unfold allLegs
  simp only [ite_eq_left (hw _),ite_eq_left (plain s a w _),map_prod]
  change ((s/a.val)^Δ)^w.1 • (∏ i, fieldAt Δ (narrow s a (w.2 i)).pin) = _
  rw [← show (∏ _ : Fin w.1, (s/a.val)^Δ) = ((s/a.val)^Δ)^w.1 by
    rw [prod_const,card_univ,Fintype.card_fin],← Finset.prod_smul]
  exact prod_congr rfl fun i _ => field hs a Δ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Plain
import Mathlib.Tactic.Linarith

/-! Supply the three comparison errors for a physical reference
pair with any common color. The relative time of the inserted
sphere and the absolute time of the reference are kept distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point radius)
open Relay.Era.Middle.Reference (localSphere)
open Lag.Puncture
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {N : Tuning κ}
    {u v : ℤ} {A B Z : ℝ} {x y : Point 2} {L : Space Direction →ₗ[Direction] Direction}
    {O : Multiset Flow.Mark.Leg → Prop} {f : Flow.Family → Direction}
    {t₀ : F.Tone} {b : Book κ} {k l P : ℕ}

theorem prices (h : Match.Access t₀ b L O P y u B k Z f)
    (hP : 2+2*Reconcile.Endpoint.length F ≤ P)
    (he : F.ends = b.ends) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    (ha : Room.Ample F N F.bound) (hA : 1 ≤ A)
    (hB : Match.reserve F * (budget F N * A) ≤ B)
    (hu : |(u:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) (hl : (l:ℝ) ≤ A)
    (hy : radius (y - origin t₀) ≤ Real.exp A)
    (hx : radius (y + x - origin t₀) ≤ Real.exp A)
    (h₀ : 4*F.period^v ≤ radius x)
    (h₁ : 4*F.period^v ≤ radius (x - Tile.axis (F.tone u).val))
    (i : Fin 2) :
    Match.Prices F b L k Z f (diagram F N u v i) (localSphere F u v x) l := by
  have hc := clear hf ha.margins h₀ h₁ i
  obtain ⟨t,ht⟩ := scope hA hu hv hy
    (show Room.Proper F (diagram F N u v i) from ⟨hc.legal,hc.tuned⟩)
  have hb := mul_le_mul_of_nonneg_right (two F N) (zero_le_one.trans hA)
  have hr : A ≤ budget F N * A := by linarith only [hb,hA]
  have hj : |((v-u:ℤ):ℝ)| ≤ budget F N * A := by
    rw [Int.cast_sub]
    exact (abs_sub ..).trans (((add_le_add hv hu).trans_eq (two_mul A).symm).trans hb)
  refine Match.plain (ξ := (F.tone u).val⁻¹ • x) h ht (plain _ _) hP he hf hp ha hc
    (by linarith only [hb,hA]) hB (hu.trans hr) hj (hl.trans hr) ?_
  change radius (y + F.period^u • (F.period^u)⁻¹ • x - _) ≤ _
  rw [smul_inv_smul₀ (zpow_pos F.period_pos _).ne']
  exact hx.trans (Real.exp_le_exp.mpr hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end

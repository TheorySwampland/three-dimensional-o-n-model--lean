module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Completion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
import Mathlib.Tactic.Positivity

/-! The neighborhood germ of each lifted planar patch is already
readable in the full record on the time-zero plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open Filter MeasureTheory Set Metric QFTInfra.Foundation Critical
open Recovery.Strong.Magnetic (info info_mono)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (record strip upper lower)
open scoped Topology

/-- Completed open neighborhoods give the same patch germ along a decreasing cofinal width. -/
theorem patchGerm_eq (μ : FieldLaw 2) (K : Set ℂ) {d : ℕ → ℝ} (hp : ∀ n, 0 < d n)
    (hd : Antitone d) (ht : Tendsto d atTop (𝓝 0)) :
    patchGerm μ K = ⨅ n, completed μ (info (thickening (d n) (planeLift '' K))) := by
  rw [patchGerm,Separation.Boundary.germ_eq _ hp ht]
  exact completed_iInf_nat fun _ _ hij => info_mono (thickening_mono (hd hij) _)

/-- The lifted patch lies in every open time slab used to define `zeroRecord`. -/
theorem germ_le_zeroRecord (K : Set ℂ) : Separation.Boundary.germ (planeLift '' K) ≤ zeroRecord := by
  change Separation.Boundary.germ (planeLift '' K) ≤ ⨅ n, info (strip normal 0 (thickness n))
  refine le_iInf fun n => ?_
  have hn : 0 < thickness n := by unfold thickness; positivity
  refine (Separation.Boundary.germ_le hn).trans (info_mono ?_)
  intro x hx
  obtain ⟨_,⟨z,_,rfl⟩,hz⟩ := mem_thickening_iff.mp hx
  have h : |x 0| < thickness n := by
    simpa only [Real.dist_eq,show planeLift z 0 = 0 from rfl,sub_zero] using
      (dist_le_pi_dist x (planeLift z) 0).trans_lt hz
  simpa only [strip,upper,lower,normal,Set.mem_inter_iff,Set.mem_ofPred_eq,zero_sub,zero_add] using abs_lt.mp h

theorem patch_le_zeroRecord (μ : FieldLaw 2) (K : Set ℂ) :
    patchGerm μ K ≤ completed μ zeroRecord := completed_mono (germ_le_zeroRecord K)

theorem J0_le_zeroRecord (μ : FieldLaw 2) (V : Set ℂ) : J0 μ V ≤ completed μ zeroRecord :=
  (J0_le_small (show (0:ℝ) < 1 from zero_lt_one)).trans <|
    iSup_le fun K => iSup_le fun _ => patch_le_zeroRecord μ K

theorem J_le_zeroRecord (μ : FieldLaw 2) (E : Set ℂ) : J μ E ≤ completed μ zeroRecord :=
  iSup_le fun V => iSup_le fun _ => J0_le_zeroRecord μ V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end

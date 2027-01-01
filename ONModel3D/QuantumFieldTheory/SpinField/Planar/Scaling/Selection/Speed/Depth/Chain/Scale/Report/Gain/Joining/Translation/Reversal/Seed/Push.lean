module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.LocalAtoms

/-! Reindex a source through any embedding that preserves its marked assignment. Only the initial graph and the visited sites enter the proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}

variable {φ : State I Z F u r X → State I Z F u r V} (hφ : Measurable φ)
    (hx : X ⊆ V)
    (hm : ∀ Y (hY : Y ⊆ X) w, φ (Columns.marked I z hY w) =
      Columns.marked I z (hY.trans hx) w)

include hm

omit [Fintype A] [MeasurableSpace A] [Nonempty A] in
theorem push_source (hY : Y ⊆ X) (w : ↥Y → A) :
    b₀.source I z V Y w = N.reindex φ hφ (b₀.source I z X Y w) := by
  apply N.ext
  intro f
  rw [N.eval_reindex,b₀.evaluate I z (hY.trans hx),b₀.evaluate I z hY]
  refine congrArg (N.eval _ (b₀.placed Y w)) (Table.ext fun a => ?_)
  rw [N.pre_apply,N.pre_apply,N.pre_apply,hm Y hY]

omit [MeasurableSpace A] [Nonempty A] in
theorem push_atoms (v : Site → A → ℝ) (U : Finset Site) (l : ℕ) :
    localAtoms b₀ I z V v (U ∩ X) l =
      N.reindex φ hφ (localAtoms b₀ I z X v U l) := by
  rw [localAtoms,inter_eq_left.mpr (inter_subset_right.trans hx),localAtoms,map_sum]
  refine sum_congr rfl fun Y hY => ?_
  have hy : Y ⊆ X := (mem_powersetCard.mp hY).1.trans inter_subset_right
  rw [map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,push_source b₀ I z hφ hx hm hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

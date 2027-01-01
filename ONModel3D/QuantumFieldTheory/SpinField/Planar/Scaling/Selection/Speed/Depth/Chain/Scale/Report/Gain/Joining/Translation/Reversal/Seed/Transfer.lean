module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Push

/-! Compress the reverse activation to the register of the selected set. The surviving row is a polynomial of the prices on those same sites. -/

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

variable {φ : State I Z F u r X → State I Z F u r T.zone} (hφ : Measurable φ)
    (hx : X ⊆ T.zone)
    (hm : ∀ Y (hY : Y ⊆ X) w, φ (Columns.marked I z hY w) =
      Columns.marked I z (hY.trans hx) w)

variable [Fintype I] [DecidableEq I] [Fintype Z] {B K : ℝ}
    (P : Kernels I Z F u r T.zone η θ B C K)
include hm

include P in
theorem transfer_atoms (hu : U ⊆ T.zone) (t : ℝ) (l : ℕ) :
    Equivalent tracked X φ hφ (atoms T 1 U (spread T (b₀.source I z T.zone)) t l)
      (localAtoms b₀ I z X (wordSlope T t) U l) := by
  intro f hf
  have he := Route.Trace.restrict_atoms (f := 1) (Y := X) (t := t)
    (source_presented b₀ I z T P hu).on_set l f hf
  have h₁ : N.pre id measurable_id f = f := Table.ext fun _ => by rw [N.pre_apply,id_eq]
  rw [he,h₁,atoms_local T b₀ I z (inter_subset_left.trans hu),
    push_atoms b₀ I z hφ hx hm,N.eval_reindex]

theorem transfer_active {K₀ : ℝ} {W : Finset Site} (ha : η.val < a.val) (hb : a.val < θ.val)
    (D : Record F (State I Z F u r X) a θ K₀ W)
    (s : Scope ((record P).tighten ha hb) D tracked tracked φ X)
    (hd : D.closed) (hu : U ⊆ T.zone) (t : ℝ) (n : ℕ) :
    ((record P).tighten ha hb).activation (atoms T 1 U (spread T (b₀.source I z T.zone)) t)
      tracked measurable_tracked X n =
      N.reindex φ s.measurable (D.activation (localAtoms b₀ I z X (wordSlope T t) U)
        tracked measurable_tracked X n) := by
  exact s.project (transfer_atoms T b₀ I z s.measurable hx hm P hu t)
    (narrower (Route.Trace.closed P) ha hb) hd measurable_tracked measurable_tracked n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

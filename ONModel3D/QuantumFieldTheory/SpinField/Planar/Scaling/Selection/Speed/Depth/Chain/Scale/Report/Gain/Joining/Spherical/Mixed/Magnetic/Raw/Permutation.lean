module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Permutation
import Mathlib.Tactic.Linarith

/-! Read reindexed raw graphs in one common chart. Both chosen poles then give this scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Projection.Registration (Model)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {m : Model F} {q : ι → Atlas.Space}
    {r : ℝ} {t : Finset ι} {g h : Graph} (e : Fin g.word.1 ≃ Fin h.word.1)
    (hw : ∀ i, g.word.2 i = h.word.2 (e i)) (hp : ∀ i, g.pole i = h.pole (e i))

include hw hp

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide}
    {C A Δ : ℝ}

theorem globalAt_perm (p : Grade.Raw l b η C A Δ) (hf : Fit F)
    (hg : m.Valid q r t g) (hsmall : m.radius*r ≤ 1) :
    globalAt p m g = globalAt p m h := by
  have hh := Graph.valid_perm e hw hp hg
  have hd : 2 ≤ m.guard := by linarith only [(Graph.span hf m.spacing).1,hf.one]
  let z := Graph.chosen m.guard F.ratio.val g
  have hz : ‖z‖ = 1 := Graph.chosen_norm ..
  have hc := hg.2.1.chosen_clear hd F.ratio_ge (fun i => (Pocket.radius_bound hg i).trans hsmall)
  have ht := Graph.clearance_perm e hw hp hc
  have hs := Graph.state_perm b p.L p.D e hw hp hf
    (hg.2.1.legal hc (Graph.span hf m.spacing).1 hf.one F.ratio_ge hz)
    (hh.2.1.legal ht (Graph.span hf m.spacing).1 hf.one F.ratio_ge hz)
  exact (congrArg p.L hs).trans (independence p hf hh.2.1 m.spacing hh.2.2.1 hz ht
    (fun i => (Pocket.radius_bound hh i).trans hsmall)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end

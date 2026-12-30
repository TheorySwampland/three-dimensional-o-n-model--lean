module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Log

/-! The exact complete likelihood contains the corrected private
fee. After subtracting the fine defect, only the local disclosure
likelihoods remain, with no estimate of the partial field needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)
open Real (log)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}

omit [Nonempty V] in
theorem Tape.Presents.entry (h : W.Presents J u v F p l L' L κ D) (hκ : 0 < κ)
    (x : Ω) : 0 < entries u (box (8*R')) (J.X x) :=
  (pow_pos hκ _).trans_le (h.floor.entries _ _)

namespace Schedule

variable {a' : ℕ} (h : Schedule W p l t H f r)
    (hw : W.Presents J u v F p l L' L κ D)
    (g : Fits m l H d L' L a' a R' R)

include h hw g

theorem identity (hκ : 0 < κ) (hz : Coupled r W x z) :
    J.adjusted u F L' L t x z = (r.process W p l t).difference J.Q x z := by
  rw [Trial.Joint.adjusted,Trial.defect,Real.log_div (hw.entry hκ _).ne' (hw.entry hκ _).ne',
    h.fees hw g hz,Experiment.difference,hw.likelihood,hw.likelihood]
  have he (j : Fin n) (y : Ω) :
      (r.process W p l t).localRate J.Q j y ((r.process W p l t).mark j y) =
        W.rate J p l t (r.task j) y := rfl
  simp_rw [he]
  ring

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end

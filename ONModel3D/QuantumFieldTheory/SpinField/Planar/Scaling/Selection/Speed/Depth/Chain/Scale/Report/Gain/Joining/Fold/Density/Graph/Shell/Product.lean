module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
import Mathlib.Tactic.Ring

/-! The vacuum subtraction uses the same exterior index as the unmodified term. Rescale only after the lag has been attached to the measured column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell

open Filter Network MeasureTheory
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Real (exp log)
open scoped Topology

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables} {δ : ℝ} {b : P → ℝ}
    {Y : F.Quantity o P}


variable {f : P → Q} (hf : Measurable f) (hY : Y.weight = Weight.one)

def on_sum {I : Type*} [Fintype I] {A : I → F.Quantity o Q}
    {c : Weight Q} (hc : ∀ i, (A i).weight = c)
    (h : ∀ i, Timed F (Time.discount F δ) b (((A i).pull f hf).weigh Y hY)) :
    Timed F (Time.discount F δ) b (((Symbol.sum A c hc).pull f hf).weigh Y hY) := by
  refine ⟨fun T => ∑ i, (h i).map T,Finset.analyticAt_fun_sum _ fun i _ => (h i).analytic,?_⟩
  intro T u p
  have he : (((Symbol.sum A c hc).pull f hf).weigh Y hY).map T (u,p) =
      ∑ i, (((A i).pull f hf).weigh Y hY).map T (u,p) := by
    change (1 * (∑ i, (A i).map T) (u,f p)) * Y.map T (u,p) =
      ∑ i, 1 * (A i).map T (u,f p) * Y.map T (u,p)
    rw [← Table.eval_apply,map_sum,Finset.mul_sum,Finset.sum_mul]
    rfl
  rw [he]
  refine (hasSum_sum (s := Finset.univ) fun i _ => (h i).sum T u p).congr_fun fun n => ?_
  rw [← Table.eval_apply,map_sum,Finset.mul_sum]
  rfl

set_option maxHeartbeats 1600000 in
def on_scale {Z : F.Quantity o Q} (hZ : Z.weight = Weight.one)
    (h : Timed F (Time.discount F δ) b ((Z.pull f hf).weigh Y hY))
    (A : F.Quantity o Q) (c : Weight Q) {g : Q → ℝ} (hg : Measurable g) :
    Timed F (Time.discount F δ) b (((F.scale (A.weigh Z hZ) c g hg).pull f hf).weigh Y hY) := by
  let R := (F.scale A c g hg).pull f hf
  let z := h.left_weigh R (Symbol.pull_one hZ f hf)
  refine ⟨z.map,z.analytic,?_⟩
  intro T u p
  rw [show (((F.scale (A.weigh Z hZ) c g hg).pull f hf).weigh Y hY).map T (u,p) =
      (R.weigh ((Z.pull f hf).weigh Y hY) (Symbol.pull_one hZ f hf)).map T (u,p) from ?_]
  · exact z.sum T u p
  let a := Weight.trim A.weight c g F.bound (f p) *
    (A.weight.level u (f p) / c.level u (f p))
  change 1 * (a * (A.map T (u,f p) * Z.map T (u,f p))) * Y.map T (u,p) =
    1 * (a * A.map T (u,f p)) * (1 * Z.map T (u,f p) * Y.map T (u,p))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shell
end

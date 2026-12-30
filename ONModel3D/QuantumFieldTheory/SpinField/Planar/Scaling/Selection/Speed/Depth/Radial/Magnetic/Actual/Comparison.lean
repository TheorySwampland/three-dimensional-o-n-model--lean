module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Error

/-! Compare two actual trajectories using only the expansion of the
word probabilities on each layer. Their exact update supplies the
forward detector equation at the same order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Asymptotics Filter Reference Meet Meet.Reading Meet.Clipping Meet.Trajectory
open Chain.Scale.Report (Track gap)

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b m : ℕ} {K : Channel b A} {u : Letters A}
    {l : Filter ℕ} {w : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p z : ℕ → ℤ → Letters A}

namespace Test

def samples (hκ : 0 < κ) (hz : ∀ s i, Lower (z s i) κ) (s : ℕ) (i : ℤ) :
    Reading.Sample (tests A) (z s i) :=
  sample _ (Reading.positive (hz s i) hκ)

theorem mild (l : Filter ℕ) (hκ : 0 < κ) (hz : ∀ s i, Lower (z s i) κ) :
    Mild l (fun s i => ‖(samples hκ hz s i).embed‖) := by
  apply (Mild.const l (1 : ℝ)).mono
  refine .of_forall fun s i => ?_
  rw [norm_norm]
  exact norm_embed _

end Test

namespace Linked

variable (h : Linked l w m K u κ D p z)

def change := laws (Test.samples h.lower h.target.floor) - laws (Test.samples h.lower h.source.floor)

theorem step (i : Position l (size D p z w m)) :
    ∀ᶠ s in l, gap D p z s (i.val s+1) =
      (Test.tests A).cylinders.operator (D.pull K) (h.change s (i.val s)) := by
  filter_upwards [h.updates i] with s hs
  rw [change,Pi.sub_apply,Pi.sub_apply,map_sub,Detection.Cylinders.operator_apply,
    Detection.Cylinders.operator_apply,laws,laws,Sample.entries_eq,Sample.entries_eq]
  exact congrArg₂ (· - ·) ((D.read_pull K _).trans (congrArg D.read hs.1)).symm
    ((D.read_pull K _).trans (congrArg D.read hs.2)).symm

/-- The two series have a common truncation threshold because the
detector at the next layer is itself a finite word test. -/
theorem comparison {R : ℕ → ℤ → Row (Test.tests A) X}
    (he : Row.Expands l (size D p z w m) R (gap D p z) h.change) :
    let Z₀ := Test.samples h.lower h.source.floor
    Layer.Comparison l (size D p z w m) Z₀ cubes (Row.base Z₀ R (D.pull K)) p := by
  intro Z₀
  let P := Test.samples h.lower h.target.floor
  obtain ⟨d,hd⟩ := h.reports Z₀
  let H : ∀ s i, (Reading.reports cubes Z₀ p s i).Control
      (Chain.Scale.Report.weight d 2) (Test.cost (d 2)) :=
    fun s i => Test.control _ (p s i) d
  refine ⟨gap D p z,_,_,H,hd,Test.detector_input Z₀ P H h.positive hd D,
    he.taylor Z₀ h.step ?_ ?_⟩
  · exact Clipping.normalized H (q := laws Z₀) (fun s i => (Z₀ s i).law_one)
      (fun s i n x _ => (Z₀ s i).average_one (cubes.box n) x)
  intro i N
  refine (Test.error Z₀ P H h.positive hd i N).congr_left fun s => ?_
  change _ - laws P s (i.val s) =
    _ - (laws Z₀ s (i.val s) + (laws P s (i.val s) - laws Z₀ s (i.val s)))
  rw [add_sub_cancel]
  rfl

end Linked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end

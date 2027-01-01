module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Series

/-! Place all the descendants in one sensor. A central descendant is read in the original Euclidean chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Selection.Letter.Packet.Field (probability rebase)
open Selection.Letter.Packet.Sensor (Approaches)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
variable {Q : FieldLaw 2} {W : Reader A} {K : Channel (width m) A} {c : Spacing}

variable {B : Type} [Fintype B] {Y : Reader B} {μ : FieldLaw 2} {V : Set (Point 2)}
    {n k N : ℕ} {Z : Finset Site} {y : Site} {a : Decoder Index A}
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (offset child)

open Experiment.Reading (shrink restore)

def fineCell (d : Cell μ Y V) (a : Decoder Index A) (Δ : ℝ) (m n : ℕ) (y : Site) :
    Cell μ (evaluation (view Δ m n y a) tests) V where
  decoder := view Δ m n y a
  original _ := rfl
  image := d.image
  same := d.same
  support := d.support

def finer (Δ : ℝ) (m n : ℕ) (d : Outer μ Y k N Z) (a : Decoder Index A) :
    Sensor (Field 2) A where
  read ω y := if h : ancestor m n y ∈ Z ∧ ancestor m n y ∉ box N then
    (fineCell (d _ h.1 h.2) a Δ m n y).reader.law ω
    else (evaluation a tests).sensor.read ((D Δ m)^[n] ω) y
  measurable y x := by
    by_cases h : ancestor m n y ∈ Z ∧ ancestor m n y ∉ box N
    · simp only [dite_eq_left h]
      exact (fineCell (d _ h.1 h.2) a Δ m n y).reader.measurable x
    simp only [dite_eq_right h]
    exact ((evaluation a tests).sensor.measurable y x).comp
      ((Selection.Letter.Packet.Sensor.measurable Δ m).iterate n)

theorem finer_outside (d : Outer μ Y k N Z) (hz : ancestor m n y ∈ Z)
    (he : ancestor m n y ∉ box N) (ω : Field 2) :
    (finer Δ m n d a).read ω y =
      (fineCell (d _ hz he) a Δ m n y).reader.law ω := dite_eq_left ⟨hz,he⟩

theorem finer_inside (d : Outer μ Y k N Z) (hy : ancestor m n y ∈ box N)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω) (ω : Field 2) :
    (finer Δ m n d a).read ((shrink Δ m)^[n] ω) y = W.sensor.read ω y := by
  have hu : ∀ n : ℕ, (D Δ m)^[n] ((shrink Δ m)^[n] ω) = ω := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply',Experiment.Reading.restore,ih]
  have hh : ¬ (ancestor m n y ∈ Z ∧ ancestor m n y ∉ box N) := fun h => h.2 hy
  simp only [finer,dite_eq_right hh,hu]
  exact ha (ω.comp (Reference.translate y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end

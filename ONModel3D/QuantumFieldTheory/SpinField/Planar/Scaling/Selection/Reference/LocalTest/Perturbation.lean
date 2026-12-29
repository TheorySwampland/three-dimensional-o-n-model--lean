module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.JetSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Prediction

/-! The finite input is the full sum over children, including sites omitted by the block kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series MvPowerSeries Meet.Restart.Layer
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} {m : ℕ} {B : Channel (width m) A} {hB : B.push q = q}
    (e : Estimates hB) (h : Action.Series ι (regular hB))

def weight_box (h0 : Series.term 0 h = 0) (n : ℕ) : Density ι e :=
  boltzmann e (fun d => potential hB n (Series.term d h)) (by rw [h0,potential_zero])

def weight_site (h0 : Series.term 0 h = 0) (n : ℕ) (i : Site) : Density ι e :=
  boltzmann e (fun d => Meet.Restart.Layer.split hB n i (Series.term d h)) (by rw [h0,split_zero])

def weight_complement (h0 : Series.term 0 h = 0) (n : ℕ) (i : Site) : Density ι e :=
  boltzmann e (fun d => potential hB n (Series.term d h) - Meet.Restart.Layer.split hB n i (Series.term d h))
    (by rw [h0,potential_zero,split_zero,sub_zero])


theorem box_factor (h0 : Series.term 0 h = 0) (n : ℕ) (i : Site) :
    (weight_box e h h0 n).operator =
      (weight_complement e h h0 n i).operator * (weight_site e h h0 n i).operator := by
  let v := fun d => potential hB n (Series.term d h)
  let a := fun d => Meet.Restart.Layer.split hB n i (Series.term d h)
  have hz : a 0 = 0 := by unfold a; rw [h0,split_zero]
  have hv : v 0 = 0 := by unfold v; rw [h0,potential_zero]
  have hw := boltzmann_add e (v-a) a (by rw [Pi.sub_apply,hv,hz,sub_zero]) hz
  simp only [sub_add_cancel] at hw
  exact hw

theorem excludes_complement (h0 : Series.term 0 h = 0) (n : ℕ) (i : Site) :
    (weight_complement e h h0 n i).excludes i := by
  let g := fun d => potential hB n (Series.term d h) - Meet.Restart.Layer.split hB n i (Series.term d h)
  have hz : g 0 = 0 := by unfold g; rw [h0,potential_zero,split_zero,sub_zero]
  have hu (f : regular hB) (hf : eliminate e i f = f) (u : regular hB)
      (hv : eliminate e i u = u) : eliminate e i (times f u) = times f u := by
    exact fixed_times e i f hf u hv
  let P := fun (_ : ι →₀ ℕ) (f : Unit → regular hB) => eliminate e i (f ()) = f ()
  intro d
  exact boltzmann_induction e (fun _ : Unit => g) (fun _ => hz) P
    (Subtype.ext (condition_one _)) (fun _ => map_zero _)
    (fun _ _ _ hf hg => (map_add _ _ _).trans (congrArg₂ (· + ·) hf hg))
    (fun _ _ f g hf hg => hu (f ()) hf (g ()) hg)
    (fun _ c _ hf => (map_smul _ _ _).trans (congrArg (c • ·) hf))
    (fun a => Subtype.ext (Meet.Restart.Layer.outside hB n i (Series.term a h))) d

variable {e h}
    {T : Action.Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}

theorem predicts (ht : ∀ x (hx : Series.term 0 x = 0),
    Approaches (weight_box e x hx) (fun n => cubes.box n) (T x)) :
    Letter.Center.Prediction (reverse e) T where
  initial x hx := (ht x hx).start
  causal x y hx hy d hxy := by
    refine (ht x hx).determined (ht y hy) (Eventually.of_forall fun n => ?_)
    exact boltzmann_prefix e _ _ _ _ fun c hc =>
      congrArg (potential hB n) (hxy c (Nat.lt_succ_of_le hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

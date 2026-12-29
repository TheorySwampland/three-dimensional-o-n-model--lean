module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.FineClose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Discard

/-! Puncturing the parent deletes the fine conditional in the limiting prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion
open Reference.Action Reference.Action.Series
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB}
    {h : Action.Series ι (regular hB)} {h0 : Series.term 0 h = 0}
    {i : Site} {U : (ι →₀ ℕ) → Module.End ℝ (regular hB)}

omit [Fintype ι] in
theorem fine_close_response (e : Estimates hB) (h : Action.Series ι (regular hB))
    (h0 : Series.term 0 h = 0) (hh : Homogeneous q) (S : ℕ → Finset Site)
    {u : ℕ → regular hB} {f : regular hB} (hu : Close u (fun _ => f)) (d : ι →₀ ℕ) :
    Close (response (weight_box e h h0) S u d)
      (response (weight_box e h h0) S (fun _ => f) d) := by
  let H : Potential ι hB := fun n a => Meet.Restart.Layer.potential hB n (Series.term a h)
  have hH (n) : H n 0 = 0 := by unfold H; rw [h0,Meet.Restart.Layer.potential_zero]
  refine close_response S (moderate_entry e hH fun c =>
    Meet.Restart.Layer.potential_moderate hB hh (Series.term c h)) ?_ (fun _ => Close.refl _) hu d
  exact hu.moderate (Moderate.const _)

theorem Predicts.omit_root (k : Predicts (weight_box e h h0) (puncture (parent B i)) U)
    (hc : Mixing.Interior B) (hh : Homogeneous q) (f : regular hB) :
    lift U (lift ((weight_root e h h0 hh i).gamma i) (Series.embed f)) = lift U (Series.embed f) := by
  apply Series.ext
  intro d
  rw [lift_term,lift_embed]
  simp only [lift_embed]
  let g := fun a : (ι →₀ ℕ) × (ι →₀ ℕ) => fun n => (weight_site e h h0 n i).gamma i a.2 f
  have ht : Strong hB (fun n => ∑ a ∈ antidiagonal d, read (weight_box e h h0 n)
      (puncture (parent B i) n) (g a n) a.1) (∑ a ∈ antidiagonal d,
      U a.1 ((weight_root e h h0 hh i).gamma i a.2 f)) := by
    refine Strong.finite _ fun a _ => ?_
    have hr := fine_delete_close e h h0 hh i f a.2
    have hp := fine_close_response e h h0 hh (puncture (parent B i)) hr a.1
    exact strong_of_close hp (k _ _)
  refine ht.congr (v := fun n => read (weight_box e h h0 n)
    (puncture (parent B i) n) f d) ?_ |>.unique (k d f)
  refine Eventually.of_forall fun n => ?_
  have he := posterior_omit (w := weight_box e h h0 n) hc i
    (notMem_erase (parent B i) (cubes.box n)) (Series.embed f)
  rw [finite_deletion] at he
  replace he := congrArg (Series.term d) he
  rw [operate,lift_term,lift_embed] at he
  simp only [lift_embed] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

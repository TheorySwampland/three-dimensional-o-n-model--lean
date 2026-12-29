module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Gradient

/-! Finite posterior evaluation preserves rapidly vanishing changes of
test at every order. This allows the input to be a convergent sequence
of local generators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

open Restart.Layer (potential_moderate)

variable [DecidableEq ι] {f g : ℕ → regular hk} {u : regular hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem finite_moderate (hh : Homogeneous q) (e : Estimates hk) (h₀ : h 0 = 0) :
    ∀ d, Moderate (fun n => (finiteWeights e h h₀ n).entry d) := by
  let v : Potential ι hk := fun n d => potential hk n (h d)
  have h₁ (n) : v n 0 = 0 := by unfold v; rw [h₀,potential_zero]
  exact moderate_entry e h₁ (fun d => potential_moderate hk hh (h d))

theorem finite_close_input (hh : Homogeneous q) (e : Estimates hk) (h₀ : h 0 = 0)
    (S : ℕ → Finset Site) (hf : Moderate f) (hg : Close f g) (d : ι →₀ ℕ) :
    Close (response (finiteWeights e h h₀) S f d) (response (finiteWeights e h h₀) S g d) :=
  close_response S (finite_moderate hh e h₀) hf (fun _ => Close.refl _) hg d

theorem Screen.close_input (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) (hf : Close f (fun _ => u))
    (d : ι →₀ ℕ) :
    Close (response (finiteWeights e h h₀) cubes.box f d) (fun _ => T d u) := by
  obtain ⟨V,hV,hc⟩ := he.approaches hh h₀
  rw [hT.determined hV (d := d) (.of_forall fun _ _ _ => rfl)]
  exact (finite_close_input hh e h₀ cubes.box (hf.moderate (Moderate.const u)) hf d).trans
    (hc d u)

theorem Screen.variable_input (he : Screen e) (hh : Homogeneous q) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) cubes.box T) (hf : Close f (fun _ => u))
    (d : ι →₀ ℕ) :
    Tendsto (fun n => (read (finiteWeights e h h₀ n) (cubes.box n) (f n) d).val) atTop
      (𝓝 (T d u).val) := by
  have ht := (he.close_input hh hT hf d).tends
  simpa only [sub_add_cancel,zero_add,response] using
    ht.add (tendsto_const_nhds (x := (T d u).val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approach

/-! The summable shell increments give one genuine response at each order.
Linearity is inherited by uniqueness in the original Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

theorem realize (w : ℕ → Density ι e)
    (h : ∀ d f, Small (fun n => read (w (n+1)) (cubes.box (n+1)) f d -
      read (w n) (cubes.box n) f d)) :
    ∃ T : (ι →₀ ℕ) → Module.End ℝ (regular hk), Approaches w cubes.box T ∧
      ∀ d f, Close (fun n => read (w n) (cubes.box n) f d) (fun _ => T d f) := by
  choose T ht hc using fun d f => limit (fun n => read (w n) (cubes.box n) f d)
    (fun n => supported_read (w n) (cubes.box n) f d) (h d f)
  have ha (d : ι →₀ ℕ) (f g : regular hk) : T d (f+g) = T d f + T d g := by
    apply Subtype.ext
    refine tendsto_nhds_unique (ht d (f+g)) ?_
    simp only [read,map_add,Submodule.coe_add]
    exact (ht d f).add (ht d g)
  have hs (d : ι →₀ ℕ) (c : ℝ) (f : regular hk) : T d (c • f) = c • T d f := by
    apply Subtype.ext
    refine tendsto_nhds_unique (ht d (c • f)) ?_
    simp only [read,map_smul,Submodule.coe_smul_of_tower]
    exact (ht d f).const_smul c
  exact ⟨fun d => { toFun := T d, map_add' := ha d, map_smul' := hs d },ht,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

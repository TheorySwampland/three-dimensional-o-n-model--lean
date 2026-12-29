module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed

/-! Read normalized deletion and insertion at a fixed coarse letter in the all-moment algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk} {w : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}

def likelihood (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) :=
  (label (hk := hk)).pull K {i} x ⟨_,regular_one e⟩

def missingLetter (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    (U : (ι →₀ ℕ) → Module.End ℝ (regular hk)) : Row ι hk := fun d => U d (likelihood e i x)

def filledAt (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)
    (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (f : regular hk) : Row ι hk :=
  fun d => atLetter e i x (T d f)

omit [Fintype ι] in
theorem Predicts.removed (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    convolve (fun d => U d ((label (hk := hk)).pull K {i} x f))
      (filledAt e i x T (undoLetter e i x)) = filledAt e i x T f := by
  rw [convolve_comm]
  funext d
  have he := atLetter_mask e i x _ _ (h.transfer k x f d)
  rw [map_sum] at he
  refine (sum_congr rfl fun a _ => ?_).trans he
  unfold filledAt
  rw [times_comm,← atLetter_outer e i x (k.outside _ _),times_comm]

theorem Predicts.returned (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) :
    convolve (missingLetter e i x U) (filledAt e i x T f) =
      (fun d => U d ((label (hk := hk)).pull K {i} x f)) := by
  rw [← h.removed k x f,← convolve_assoc e,convolve_comm (missingLetter e i x U),convolve_assoc e]
  have he := h.removed k x ⟨_,regular_one e⟩
  unfold missingLetter likelihood
  rw [he,convolve_comm]
  apply funext
  intro d
  simp only [convolve,filledAt,h.approaches.fixed,apply_ite (atLetter e i x),map_zero,atLetter_one]
  rw [Finset.sum_eq_single_of_mem (0,d) (mem_antidiagonal.mpr (zero_add d))]
  · rw [ite_eq_left rfl]
    exact DFunLike.congr_fun (multiply_one e) _
  intro a ha hn
  rw [ite_eq_right (show a.1 ≠ 0 from fun h' =>
    hn (Prod.ext h' (by simpa [h'] using mem_antidiagonal.mp ha))),times_comm]
  exact map_zero (multiply _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MarkedAtom

/-! The marker transfer and exterior-range identities pass to every genuine response limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion

variable {ι : Type*} {e : Estimates hk} {w : ℕ → Density ι e}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}

theorem Predicts.outside (k : Predicts w (puncture i) U) (f : regular hk) (d : ι →₀ ℕ) :
    eliminate e i (U d f) = U d f := by
  refine ((k d f).projected e i).congr (v := fun n => read (w n) (puncture i n) f d) ?_
    |>.unique (k d f)
  refine Eventually.of_forall fun n => ?_
  let g := read (w n) (puncture i n) f d
  have hg := supported_read (w n) (puncture i n) f d
  apply Subtype.ext
  change condition q i g.val = g.val
  rw [← (show (source hk).localize (puncture i n) g.val = g.val from hg),
    Sample.localize_apply,Sample.projection]
  exact condition_expand (notMem_erase _ _) _

variable [DecidableEq ι]

theorem Predicts.transfer (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (x : ↥({i} : Finset Site) → A) (f : regular hk) (d : ι →₀ ℕ) :
    flag {i} x (∑ a ∈ antidiagonal d, times (T a.1 (undoLetter e i x))
      (U a.2 ((label (hk := hk)).pull K {i} x f))) = flag {i} x (T d f) := by
  have hs := Strong.finite (antidiagonal d) (fun a _ =>
    (h a.1 (undoLetter e i x)).product (k a.2 ((label (hk := hk)).pull K {i} x f)))
  refine (Strong.mark e {i} x hs).congr
    (v := fun n => flag {i} x (read (w n) (cubes.box n) f d)) ?_
      |>.unique (Strong.mark e {i} x (h d f))
  obtain ⟨m,hm⟩ := cubes.cover {i}
  filter_upwards [eventually_ge_atTop m] with n hn
  exact read_transfer (w n) (singleton_subset_iff.mp (hm.trans (cubes.increase hn))) x f d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

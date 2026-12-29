module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingLimit

/-! The full response determines each missing-site coefficient by triangular induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} {w v : ℕ → Density ι e}
    {T U V : (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}

theorem Predicts.deleted_formula (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (f : regular hk) (d : ι →₀ ℕ) :
    U d f = times (uncovered e i) (adjusted e i T f d -
      ∑ a ∈ earlier d, times (adjusted e i T ⟨_,regular_one e⟩ a.1) (U a.2 f)) := by
  have hs := Strong.finite (earlier d) (fun a _ =>
    (h.adjusted_limit i ⟨_,regular_one e⟩ a.1).product (k a.2 f))
  refine ((disclosed_limit e i).product ((h.adjusted_limit i f d).sub hs)).congr
    (v := fun n => read (w n) (puncture i n) f d) ?_ |>.unique (k d f) |>.symm
  obtain ⟨m,hm⟩ := cubes.cover {i}
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (LocalTest.deleted_formula (w n) (singleton_subset_iff.mp (hm.trans (cubes.increase hn))) f d).symm

theorem Predicts.deleted_eq (h : Predicts w cubes.box T) (k : Predicts w (puncture i) U)
    (g : Predicts v cubes.box T) (l : Predicts v (puncture i) V) : U = V := by
  funext d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    apply LinearMap.ext
    intro f
    rw [h.deleted_formula k f d,g.deleted_formula l f d]
    congr 2
    exact sum_congr rfl fun a ha => by rw [ih _ (earlier_mem ha).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

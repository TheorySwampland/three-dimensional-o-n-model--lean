module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AllMoment

/-! A single family of full-box response limits determines existence of every missing-site response. -/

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
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

def uncovered (e : Estimates hk) (i : Site) :=
  ∑ x : ↥({i} : Finset Site) → A, flag {i} x (eliminate e i ⟨_,regular_word e {i} x⟩)

theorem disclosed_limit (e : Estimates hk) (i : Site) :
    Strong hk (fun n => disclosed e i (cubes.box n)) (uncovered e i) :=
  Strong.finite _ fun x _ => Strong.mark e {i} x (Strong.punctured e i ⟨_,regular_word e {i} x⟩)

def adjusted (e : Estimates hk) (i : Site)
    (T : (ι →₀ ℕ) → Module.End ℝ (regular hk)) (f : regular hk) (d : ι →₀ ℕ) :=
  ∑ x : ↥({i} : Finset Site) → A, flag {i} x (T d (times (undoLetter e i x) f))

theorem Predicts.adjusted_limit (h : Predicts w cubes.box T) (i : Site) (f : regular hk) (d : ι →₀ ℕ) :
    Strong hk (fun n => adjust e i (w n) (cubes.box n) f d) (adjusted e i T f d) :=
  Strong.finite _ fun x _ => Strong.mark e {i} x (h _ _)

variable [DecidableEq ι]

theorem Predicts.deleted (h : Predicts w cubes.box T) (i : Site) :
    ∃ U, Predicts w (puncture i) U := by
  apply predicts_of_exists
  intro d f
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have he : ∀ a ∈ earlier d, ∃ z, Strong hk
        (fun n => read (w n) (puncture i n) f a.2) z :=
      fun a ha => ih _ (earlier_mem ha).2
    choose! z hz using he
    have hs := Strong.finite (earlier d) (fun a ha =>
      (h.adjusted_limit i ⟨_,regular_one e⟩ a.1).product (hz a ha))
    refine ⟨_,((disclosed_limit e i).product ((h.adjusted_limit i f d).sub hs)).congr ?_⟩
    obtain ⟨m,hm⟩ := cubes.cover {i}
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (deleted_formula (w n) (singleton_subset_iff.mp (hm.trans (cubes.increase hn))) f d).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

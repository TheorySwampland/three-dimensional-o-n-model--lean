module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingFormula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Weight

/-! Every coefficient of the single-site deletion differs rapidly from its limit in all finite moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk} {w : Density ι e}
    {v : ℕ → Density ι e}

omit [DecidableEq ι] in
theorem close_eliminate {f g : ℕ → regular hk} (he : Close f g) (e : Estimates hk) (i : Site) :
    Close (fun n => eliminate e i (f n)) (fun n => eliminate e i (g n)) := by
  intro p hp d
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg
    (zero_le_one.trans (Meet.Reading.Orbit.weight_one _ _)) (moment_nonneg _ _)) (fun n => ?_) (he p hp d)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (Meet.Reading.Orbit.weight_one _ _))
  rw [Pi.sub_apply,Pi.sub_apply,← map_sub]
  exact ENNReal.toReal_mono (regular_moment _ p).eLpNorm_ne_top
    (condition_moment (hk := hk) i _ _ (by omega))

theorem density_close (h : ∀ d, Close (fun n => (v n).entry d) (fun _ => w.entry d))
    (i : Site) (f : regular hk) (d : ι →₀ ℕ) :
    Close (fun n => (v n).gamma i d f) (fun _ => w.gamma i d f) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    simp only [Density.recursion _ i d]
    refine (close_eliminate ((h d).product (Close.refl (fun _ => f))
      ((h d).moderate (Moderate.const _)) (Moderate.const _)) e i).sub ?_
    refine Close.sum (earlier d)
      (fun a n => eliminate e i (times ((v n).entry a.1) ((v n).gamma i a.2 f)))
      (fun a _ => eliminate e i (times (w.entry a.1) (w.gamma i a.2 f))) (fun a ha => ?_)
    have ht := ih _ (earlier_mem ha).2
    exact close_eliminate ((h a.1).product ht ((h _).moderate (Moderate.const _))
      (ht.moderate (Moderate.const _))) e i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

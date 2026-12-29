module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Base

/-! Puncturing, observation and cylinder masks preserve rapidly localized tests with every finite moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory

/-- The common core with all finite moments for repeated formal insertions.
Spatial regularity is measured on the true square-integrable test. -/
def regular (hk : K.push q = q) : Submodule ℝ (Hilbert q) where
  carrier := {f | f ∈ rapid hk ∧ ∀ p : ℕ, MemLp f p q.toMeasure}
  zero_mem' := ⟨(rapid hk).zero_mem,fun p =>
    MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 2 q.toMeasure).symm⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨(rapid hk).add_mem hf hg,fun p =>
      ((h p).add (k p)).ae_eq (Lp.coeFn_add f g).symm⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨(rapid hk).smul_mem c hf,fun p =>
      ((h p).const_smul c).ae_eq (Lp.coeFn_smul c f).symm⟩

theorem regular_le (hk : K.push q = q) : regular hk ≤ rapid hk := fun _ hf => hf.1

theorem regular_moment (f : regular hk) (p : ℕ) : MemLp f.val p q.toMeasure := f.property.2 p

theorem regular_step (e : Estimates hk) (f : regular hk) : step hk f.val ∈ regular hk := by
  refine ⟨step_mem e ⟨_,f.property.1⟩,fun p => ?_⟩
  by_cases hp : p = 0
  · rw [hp,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact (Lp.memLp _).aestronglyMeasurable
  exact (step_moment hk _ p (by omega)).trans_lt (regular_moment f p).eLpNorm_lt_top

theorem regular_condition (e : Estimates hk) (i : Site) (f : regular hk) :
    condition q i f.val ∈ regular hk := by
  refine ⟨condition_mem e i ⟨_,f.property.1⟩,fun p => ?_⟩
  by_cases hp : p = 0
  · rw [hp,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable]
    exact (Lp.memLp _).aestronglyMeasurable
  exact (condition_moment (hk := hk) i _ p (by omega)).trans_lt (regular_moment f p).eLpNorm_lt_top

theorem regular_cut (S : Finset Site) (x : ↥S → A) (f : regular hk) :
    cut S x f.val ∈ regular hk := by
  refine ⟨cut_mem S x ⟨_,f.property.1⟩,fun p =>
    (regular_moment f p).mono (Lp.memLp _).aestronglyMeasurable ?_⟩
  filter_upwards [cut_ae S x f.val] with z hz
  rw [hz]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem regular_one (e : Estimates hk) : (Hilbert.tests q).one ∈ regular hk := by
  have ha : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] Set.univ.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _)
  refine ⟨core_le e (one_mem hk),fun p => (memLp_const (1:ℝ)).ae_eq ?_⟩
  simpa using ha.symm

theorem regular_word (e : Estimates hk) (S : Finset Site) (x : ↥S → A) :
    (Hilbert.tests q).word S x ∈ regular hk := by
  rw [← cut_one S x]
  exact regular_cut S x ⟨_,regular_one e⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

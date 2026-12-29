module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.LetterNumerator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Convolution

/-! The exterior numerator relation uniquely recovers the actual normalized posterior. -/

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Estimates hk}

omit [Fintype ι] in
theorem eliminate_blend (w : Density ι e) (i : Site) (x : Series ι (regular hk))
    (hx : linear (eliminate e i) x = x) :
    linear (eliminate e i) (w.reading x) =
      blend x (linear (eliminate e i) (w.reading (Series.embed ⟨_,regular_one e⟩))) := by
  apply Series.ext
  intro d
  rw [term_linear,blend_term,Density.reading,operate,lift_term,map_sum]
  rw [Finsupp.sum_antidiagonal_swap d
    (fun j k => times (Series.term j x) (Series.term k
      (linear (eliminate e i) (w.reading (Series.embed ⟨_,regular_one e⟩)))))]
  refine sum_congr rfl fun a _ => ?_
  have he := congrArg (Series.term a.2) hx
  rw [term_linear] at he
  rw [term_linear,Density.reading,operate,lift_embed]
  change eliminate e i (times (w.entry a.1) (Series.term a.2 x)) =
    times (Series.term a.2 x) (eliminate e i (times (w.entry a.1) ⟨_,regular_one e⟩))
  rw [times_comm,times_unit e,← fixed_times e i _ he _ (eliminate_idem _ _ _),eliminate_outer e i he]

theorem read_numerator (w : Density ι e) (i : Site)
    (x : ↥({i} : Finset Site) → A) (p : Row ι hk)
    (hp : ∀ d, eliminate e i (p d) = p d)
    (hp' : (fun d => numeratorLetter e i x (w.entry d)) =
      convolve p (fun d => eliminate e i (w.entry d))) :
    lift (w.gamma i) (linear (flag {i} x) (Series.embed ⟨_,regular_one e⟩)) = Series.ofFn p := by
  have hs : linear (eliminate e i) (Series.ofFn p) = Series.ofFn p :=
    Series.ext fun d => (term_linear _ _ d).trans (hp d)
  change operate (normalized (eliminate e i) w.operator) _ = _
  rw [← normalized_fixed w.operator_zero (eliminate_square e i) _ hs,
    normalized_same w.operator_zero,show operate w.operator (Series.ofFn p) = w.reading _ from rfl,
    eliminate_blend w i _ hs]
  apply Series.ext
  intro d
  rw [term_linear,operate,linear_embed,lift_embed,blend_term]
  simp only [term_linear,Density.reading,operate,lift_embed,term_ofFn]
  change eliminate e i (times (w.entry d) (flag {i} x ⟨_,regular_one e⟩)) = _
  rw [multiply_cut,times_unit e]
  apply (congrFun hp' d).trans
  exact sum_congr rfl fun a _ => by
    change times (p a.1) _ = times (p a.1)
      (eliminate e i (times (w.entry a.2) ⟨_,regular_one e⟩))
    rw [times_unit e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

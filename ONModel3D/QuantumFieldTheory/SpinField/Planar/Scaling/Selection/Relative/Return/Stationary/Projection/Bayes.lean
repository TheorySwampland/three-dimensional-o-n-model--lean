module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterProduct

/-! The Bayes covariance identity transfers a zero directional
posterior response to the root gradient of the actual block sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer
open Center Center.LetterFlow
open MeasureTheory Finset Module
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [DecidableEq ι] {q : Letters A} {m : ℕ} {K : Channel (width m) A}
    {hk : K.push q = q} {e : Estimates hk} {i : Site}
    {V T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {h : Series ι (regular hk)} {h₀ : term 0 h = 0}

private theorem convolve_right_zero (P : Row ι hk) : convolve P 0 = 0 := by
  funext d
  simp only [convolve,Pi.zero_apply,show ∀ w : regular hk, times w 0 = 0 from
    fun w => map_zero (multiply w),Finset.sum_const_zero]

private theorem cancel_convolve {P W : Row ι hk}
    (hp : ∃ z, times z (P 0) = ⟨_,regular_one e⟩) (he : convolve P W = 0) : W = 0 := by
  let p := ofFn P
  have hp' : ∃ z, times z (term 0 p) = ⟨_,regular_one e⟩ := hp
  have he' : blend p (ofFn W) = blend p 0 := by
    apply Series.ext
    intro d
    rw [blend_term,blend_term]
    change convolve P W d = _
    rw [he]
    simp only [Pi.zero_apply,map_zero,show ∀ w : regular hk, times w 0 = 0 from
      fun w => map_zero (multiply w),Finset.sum_const_zero]
  have hz := blend_cancel e hp' he'
  funext d
  exact congrArg (term d) hz

omit [DecidableEq ι] in
private theorem letter_base_inverse (hV : Predicts (weight_box e h h₀) (puncture i) V)
    (x : ↥({i} : Finset Site) → A) :
    ∃ z, times z (missingLetter e i x V 0) = ⟨_,regular_one e⟩ := by
  rw [hV.letter_initial]
  let p := eliminate e i (flag {i} x ⟨_,regular_one e⟩)
  have hp : eliminate e i p = p := eliminate_idem _ _ _
  refine letter_inverse e i x hp ?_
  rw [times_comm]
  change flag {i} x (times p (reverse e (undoLetter e i x))) = _
  apply restricted_ext e
  rw [← multiply_cut,← eliminate_outer e i hp]
  rw [conditional_undo e i x,times_unit e,show eliminate e i p = p from hp]

variable [Fintype ι]

theorem posterior_gradient_kernel (he : Screen e) (hh : Homogeneous q)
    (hT : Predicts (weight_box e h h₀) cubes.box T)
    (hV : Predicts (weight_box e h h₀) (puncture i) V)
    (v : regular hk) (hv : gradient hh e 0 v = 0) (j : ι) (d : ι →₀ ℕ) :
    gradient hh e i (T d (block hk hh v)) = 0 := by
  have pair (x y : ↥({i} : Finset Site) → A) :
      (atLetter e i x - atLetter e i y) (gradient hh e i (T d (block hk hh v))) = 0 := by
    let P := missingLetter e i x V
    let Q := missingLetter e i y V
    let X (z : Site) := covariance V (likelihood e i x) (shiftMap hk hh z v)
    let Y (z : Site) := covariance V (likelihood e i y) (shiftMap hk hh z v)
    let Z (z : Site) := filledAt e i x T (shiftMap hk hh z v) - filledAt e i y T (shiftMap hk hh z v)
    let W (k : ι →₀ ℕ) := (atLetter e i x - atLetter e i y) (gradient hh e i (T k (block hk hh v)))
    have hx (k : ι →₀ ℕ) : HasSum (fun z => (X z k).val) ((0 : Row ι hk) k).val :=
      (posterior_derivative_kernel he hh h₀ hT i hV hv j k (likelihood e i x)).2
    have hy (k : ι →₀ ℕ) : HasSum (fun z => (Y z k).val) ((0 : Row ι hk) k).val :=
      (posterior_derivative_kernel he hh h₀ hT i hV hv j k (likelihood e i y)).2
    have hz (k : ι →₀ ℕ) : HasSum (fun z => (Z z k).val) (W k).val :=
      (letter_block hh he hT v i x y k).congr_fun fun z => rfl
    have hq := cross_limit P Q hx hy hz (fun z => hT.cross_covariance hV x y (shiftMap hk hh z v))
    rw [convolve_right_zero,convolve_right_zero,sub_zero,convolve_assoc e] at hq
    have hPQ : convolve P (convolve Q W) = 0 := hq.symm
    have hQ := cancel_convolve (e := e) (letter_base_inverse hV x) hPQ
    exact congrFun (cancel_convolve (e := e) (letter_base_inverse hV y) hQ) d
  let R := gradient hh e i (T d (block hk hh v))
  let y : ↥({i} : Finset Site) → A := fun _ => Classical.choice inferInstance
  have hsame (x : ↥({i} : Finset Site) → A) : flag {i} x R = flag {i} x (atLetter e i y R) := by
    have hx : atLetter e i x R = atLetter e i y R := sub_eq_zero.mp (pair x y)
    rw [← flag_atLetter e i x R,hx]
  have hR : R = atLetter e i y R := by
    calc
      _ = ∑ x, (label (hk := hk)).mark {i} x R := ((label (hk := hk)).total {i} R).symm
      _ = ∑ x, (label (hk := hk)).mark {i} x (atLetter e i y R) :=
        sum_congr rfl fun x _ => hsame x
      _ = _ := (label (hk := hk)).total {i} (atLetter e i y R)
  exact (show R = eliminate e i R by rw [hR,atLetter_outside]).trans (eliminate_gradient hh e i _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

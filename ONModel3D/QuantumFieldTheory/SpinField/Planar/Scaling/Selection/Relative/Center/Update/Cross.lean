module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Cross.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.CovarianceDelete

/-! A punctured velocity involves the entire lattice, but after cross
multiplication its two insertion sums give one normalized difference.
The latter converges to the block variation in the full posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [Fintype ι] [dec : DecidableEq ι]

open Meet.Restart.Layer Reference.Action LetterFlow

variable {e : Estimates hk} {h : ℝ → Action.Series ι (regular hk)}
    {T U : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hk)} {i : Site}

omit [Fintype ι] in
private theorem filled_sum {h' : Action.Series ι (regular hk)} {h₀' : Series.term 0 h' = 0}
    {T' : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (hh : Homogeneous q) (he : Screen e)
    (hT : Predicts (weight_box e h' h₀') cubes.box T')
    (v : Row ι hk) (x y : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    HasSum (fun z => (insertRow (fun a => filledAt e i x T' (shiftMap hk hh z (v a)) -
      filledAt e i y T' (shiftMap hk hh z (v a))) d).val)
      ((atLetter e i x - atLetter e i y) (gradient hh e i
        (∑ c ∈ antidiagonal d, T' c.2 (block hk hh (v c.1))))).val := by
  have hc := Subsingleton.elim dec (Classical.typeDecidableEq ι)
  subst dec
  have hs := letter_sum hh he hT v i x y d
  simp only [insertRow,Submodule.coe_sum]
  apply hs.congr_fun
  intro z
  refine sum_congr rfl fun c _ => ?_
  rw [Pi.sub_apply,LinearMap.sub_apply]
  rfl

theorem cross_velocity (hh : Homogeneous q) (he : Screen e)
    (h₀ : ∀ s, Series.term 0 (h s) = 0)
    (hr : ∀ d, Radial d.degree (fun s => Series.term d (h s)))
    (hT : ∀ s, Predicts (weight_box e (h s) (h₀ s)) cubes.box (T s))
    (hU : ∀ s, Predicts (weight_box e (h s) (h₀ s)) (puncture i) (U s))
    (x y : ↥({i} : Finset Site) → A) (t : ℝ) :
    convolve (missingLetter e i y (U t))
        (fun d => velocity (fun s => missingLetter e i x (U s) d) t) -
      convolve (missingLetter e i x (U t))
        (fun d => velocity (fun s => missingLetter e i y (U s) d) t) =
      convolve (convolve (missingLetter e i x (U t)) (missingLetter e i y (U t)))
        (fun d => (atLetter e i x - atLetter e i y) (gradient hh e i
          (∑ c ∈ antidiagonal d,
            T t c.2 (block hk hh (velocity (fun s => Series.term c.1 (h s)) t))))) := by
  let v (a : ι →₀ ℕ) := velocity (fun s => Series.term a (h s)) t
  let f (z : Site) (a : ι →₀ ℕ) := shiftMap hk hh z (v a)
  let C (l : ↥({i} : Finset Site) → A) (z : Site) :=
    insertRow (fun a => covariance (U t) (likelihood e i l) (f z a))
  let D (z : Site) := insertRow fun a =>
    filledAt e i x (T t) (f z a) - filledAt e i y (T t) (f z a)
  have hv (l : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
      HasSum (fun z => (C l z d).val)
        (velocity (fun s => missingLetter e i l (U s) d) t).val := by
    simp only [C,insertRow,Submodule.coe_sum]
    exact velocity_missing (h := fun s a => Series.term a (h s)) he hh h₀ hr
      (fun s => (hU s).approaches) (likelihood e i l) d t
  refine cross_limit (F := C x) (G := C y) (H := D) _ _ (hv x) (hv y) ?_ ?_
  · intro d
    exact filled_sum (h' := h t) (h₀' := h₀ t) hh he (hT t) v x y d
  intro z
  unfold C D
  rw [insert_left,insert_left,insert_left]
  funext d
  rw [Pi.sub_apply,insertRow,insertRow,insertRow,← sum_sub_distrib]
  exact sum_congr rfl fun a _ => congrFun ((hT t).cross_covariance (hU t) x y (f z a.1)) a.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end

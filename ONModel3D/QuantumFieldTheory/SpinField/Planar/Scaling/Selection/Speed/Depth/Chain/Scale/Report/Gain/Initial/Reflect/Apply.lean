module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absence of positive clump tests and the matched signed
comparison suffice for every event of the inner reported table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Meet.Reading (project)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] {K m n r R : ℕ}
    {b : Bands K} {θ δ η ε E B s t : ℝ} {T : Word A m → ℝ}

/-- The local signed reading summed over the central sites. -/
def signedSum (T : Word A m → ℝ) (n : ℕ) (x : Word A R) : ℝ :=
  ∑ i ∈ box n, T (slice i m x)

theorem slice_equal {x z : Word A R} (h : project (S := box R \ box r) sdiff_subset x =
    project sdiff_subset z) {i : Site} (hi : i ∉ box (r + m)) : slice i m x = slice i m z := by
  funext j
  change Carrier.extend x (i + j.val) = Carrier.extend z (i + j.val)
  by_cases hm : i + j.val ∈ box R
  · have hout : i + j.val ∉ box r := by
      intro hc
      apply hi
      rw [Critical.mem_box_norm, Nat.cast_add]
      have he := norm_sub_le (i + j.val) j.val
      rw [add_sub_cancel_right] at he
      exact he.trans (add_le_add (Critical.mem_box_norm.mp hc) (Critical.mem_box_norm.mp j.property))
    simp only [Carrier.extend, dite_eq_left hm]
    exact congrFun h ⟨_, mem_sdiff.mpr ⟨hm, hout⟩⟩
  simp only [Carrier.extend, dite_eq_right hm]

variable [MeasurableSpace A] {p q : Letters A}

/-- The actual ratios, with no truncation of either law. -/
def logAt (p q : Letters A) (m : ℕ) (x : Word A R) (i : Site) : ℝ :=
  Real.log (entries p (box m) (slice i m x) / entries q (box m) (slice i m x))

def clean (p q : Letters A) (T : Word A m → ℝ) (n : ℕ)
    (θ δ η : ℝ) (b : Bands K) (x : Word A R) : Prop :=
  Ready (logAt p q m x) (fun i => T (slice i m x)) θ δ η b (box n)

variable [Fintype A]

theorem Signed.compares (h : Signed p q m r n R 2 θ (signedSum T n) ε E)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hroom : r + m + 2 * b.span * (2 * K) + 2 * b.span * (2 * K) ≤ n)
    (hbad : (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries p (box R) x) +
      (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries q (box R) x) ≤ B) :
    Compares p q r R 2 (ε + 2 * ((K : ℝ) * η + ((box n).card : ℝ) * δ)) (E + 2 * B) := by
  refine Guarded.release ?_ zero_le_two hbad
  refine Guarded.change h (fun x hx => Ready.ratio hx) ?_
  intro x z hx hx' hz' he
  have hd := Ready.difference hx' hz' hη hδ (r+m) (Critical.Cut.box_subset hroom)
    (fun _ _ hi => congrArg T (slice_equal hx hi))
  have ht : signedSum T n x - signedSum T n z ≤
      2 * ((K : ℝ) * η + ((box n).card : ℝ) * δ) := (le_abs_self _).trans hd
  linarith only [ht, he]

variable [MeasurableSingletonClass A]

theorem Signed.thin (h : Signed p q m r n R 2 θ (signedSum T n) ε E)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hr : r ≤ R) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hroom : r + m + 2 * b.span * (2 * K) + 2 * b.span * (2 * K) ≤ n)
    (hbad : (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries p (box R) x) +
      (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries q (box R) x) ≤ B)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (hs : ε + 2 * ((K : ℝ) * η + ((box n).card : ℝ) * δ) + t ≤ s) :
    Thin p q r R (ringEvent p q r R (t/4)) s (E + 2 * B) :=
  (h.compares hη hδ hroom hbad).thin hp hq (Critical.Cut.box_subset hr) ht ht' hs le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

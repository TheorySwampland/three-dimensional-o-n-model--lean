module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Redraw.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Stability.Factor
import Mathlib.Tactic.Ring

/-! Rewriting the finite collar redraw as a one-sided redraw gives its
variation bound from a product approximation on each label class. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest rest_iff)
open Scaling.Equator.Contact.Outer
open Hole.Assembly (divide divide_rest divide_hole)
local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "wgt" => UniqueCFT.Entropy.weight
open UniqueCFT.Entropy (weight_nonneg)
open scoped Classical

variable {α I : Type} [DecidableEq α] [DecidableEq I] {D A X Y : Finset α}

private theorem posterior_mass (μ : ProbabilityMeasure (α → Bool)) (hA : A ⊆ D)
    (f : Pat D → I) (i : I) (w : Pat D) :
    wgt μ (rest A w) * posterior μ hA f i w =
      ∑ v : Pat D, if rest A v = rest A w ∧ f v = i then wgt μ v else 0 := by
  let u := rest A w
  let e := divide hA
  have hn :
      (∑ v : Pat D, if rest A v = u ∧ f v = i then wgt μ v else 0) =
        ∑ z : Pat A, wgt μ (e.symm (u,z)) * (if f (e.symm (u,z)) = i then 1 else 0) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single u]
    · simp only [e, divide_rest, true_and]
      split <;> simp [*]
    · intro t _ ht
      simp [e, divide_rest, ht]
    · simp
  change wgt μ u * posterior μ hA f i w = _
  rw [hn, posterior, Hole.Forecast.forecast, Hole.Variance.mean, Hole.Forecast.joint_mass]
  change wgt μ u * ((∑ z : Pat A, wgt μ (e.symm (u,z)) *
    (if f (e.symm (u,z)) = i then 1 else 0)) / wgt μ u) = _
  by_cases h : wgt μ u = 0
  · have hz (z : Pat A) : wgt μ (e.symm (u,z)) = 0 := by
      have hle := Hole.Variance.le_mass (p := Hole.Forecast.joint μ hA)
        (fun s t => weight_nonneg μ (e.symm (s,t))) u z
      rw [Hole.Forecast.joint_mass, h] at hle
      exact hle.antisymm (weight_nonneg μ _)
    simp [h, hz]
  exact mul_div_cancel₀ _ h

/-- A nonnegative product on each collar label class bounds the
variation lost by conditionally redrawing one side. -/
theorem stability (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hd : Disjoint X Y) (f : Pat D → I)
    (hf : ∀ w v, rest Y w = rest Y v → f w = f v)
    (r c : Pat D → ℝ) (hr : ∀ w, 0 ≤ r w) (hc : ∀ w, 0 ≤ c w)
    (hr' : ∀ w v, rest Y w = rest Y v → r w = r v)
    (hc' : ∀ w v, f w = f v → rest X w = rest X v → c w = c v) :
    defect μ hX hY f ≤ 4 * ∑ w, |wgt μ w - r w * c w| := by
  let e := divide hY
  let zero : Pat Y := fun _ => false
  let a (u : Pat (D \ Y)) :=
    (f (e.symm (u,zero)),rest (X ∪ Y) (e.symm (u,zero)))
  let p (x : Pat (D \ Y) × Pat Y) := wgt μ (e.symm x)
  let m (u : Pat (D \ Y)) := ∑ y, p (u,y)
  have htag (u : Pat (D \ Y)) (y : Pat Y) :
      a u = (f (e.symm (u,y)),rest (X ∪ Y) (e.symm (u,y))) := by
    have h : rest Y (e.symm (u,zero)) = rest Y (e.symm (u,y)) :=
      (divide_rest hY u zero).trans (divide_rest hY u y).symm
    exact Prod.ext (hf _ _ h)
      ((rest_iff hd.symm hX (union_comm Y X) _ _).mp h).2
  have hlabel (u t : Pat (D \ Y)) (y z : Pat Y) :
      (rest (X ∪ Y) (e.symm (t,z)) = rest (X ∪ Y) (e.symm (u,y)) ∧
        f (e.symm (t,z)) = f (e.symm (u,y))) ↔ a t = a u := by
    rw [htag t z,htag u y,Prod.mk.injEq, and_comm]
  have hkeep (u t : Pat (D \ Y)) (y z : Pat Y) :
      (rest X (e.symm (t,z)) = rest X (e.symm (u,y)) ∧ f (e.symm (t,z)) = f (e.symm (u,y))) ↔
        z = y ∧ a t = a u := by
    rw [rest_iff hd hY rfl]
    simp only [e, divide_hole, and_assoc, ← hlabel u t y z]
  have hrow (u : Pat (D \ Y)) : m u = wgt μ u :=
    Hole.Forecast.joint_mass μ hY u
  have hclass (u : Pat (D \ Y)) (y : Pat Y) :
      Redraw.mass a m (a u) = wgt μ (rest (X ∪ Y) (e.symm (u,y))) *
        posterior μ (union_subset hX hY) f (f (e.symm (u,y))) (e.symm (u,y)) := by
    rw [posterior_mass, Redraw.mass, Redraw.fiber, sum_filter,
      ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simp only [hlabel, m]
    split <;> simp [*,p]
  have hcol (u : Pat (D \ Y)) (y : Pat Y) :
      Redraw.mass a (fun t => p (t,y)) (a u) =
        wgt μ (rest X (e.symm (u,y))) * posterior μ hX f (f (e.symm (u,y))) (e.symm (u,y)) := by
    rw [posterior_mass, Redraw.mass, Redraw.fiber, sum_filter,
      ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simp only [hkeep]
    rw [sum_eq_single y]
    · simp [p]
    · intro z _ hz
      simp [hz]
    · simp
  have hdef : defect μ hX hY f = Label.ringLeft a p := by
    unfold defect Label.ringLeft
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun ⟨u,y⟩ _ => ?_
    congr 2
    change _ = m u / Redraw.mass a m (a u) * Redraw.mass a (fun t => p (t,y)) (a u)
    rw [hclass u y, hcol u y, hrow u]
    simp only [Law.splitWeight, show rest Y (e.symm (u,y)) = u from divide_rest hY u y,
      div_eq_mul_inv, mul_inv]
    ring
  let R (u : Pat (D \ Y)) := r (e.symm (u,zero))
  let C (i : I × Pat (D \ (X ∪ Y))) (y : Pat Y) :=
    if h : ∃ u, a u = i then c (e.symm (h.choose,y)) else 0
  have hC (i : I × Pat (D \ (X ∪ Y))) (y : Pat Y) : 0 ≤ C i y := by
    dsimp only [C]
    split <;> first | exact hc _ | exact le_rfl
  have hR_eq (u : Pat (D \ Y)) (y : Pat Y) :
      R u = r (e.symm (u,y)) :=
    hr' _ _ ((divide_rest hY u zero).trans (divide_rest hY u y).symm)
  have hC_eq (u : Pat (D \ Y)) (y : Pat Y) :
      C (a u) y = c (e.symm (u,y)) := by
    have h : ∃ t, a t = a u := ⟨u,rfl⟩
    dsimp only [C]
    rw [dite_eq_left h]
    have ht := h.choose_spec
    have he := (hlabel u h.choose y y).mpr ht
    exact hc' _ _ he.2 ((hkeep u h.choose y y).mpr ⟨rfl,ht⟩).1
  rw [hdef, ← e.symm.sum_comp (fun w => |wgt μ w - r w * c w|)]
  have hR_prod (x : Pat (D \ Y) × Pat Y) : R x.1 = r (e.symm x) :=
    hR_eq x.1 x.2
  simpa only [hR_prod, hC_eq, p, Prod.mk.eta] using
    (factor_error a p (fun x => weight_nonneg μ (e.symm x)) R C (fun u => hr _) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end

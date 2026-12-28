module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.At
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Good
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! Translate a sampled window without changing either its labels
or the normalization of the row. Local injectivity follows from
the physical positions, including when the exterior is identified. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (cube place place_eq)
open Current.Twist.Row.Jump (mean tile tile_card)

variable {I E : Type} {s t N : ℕ} {w z : Site} {π : ↥(box N) → I} {p : I → Site}

theorem tile_mean [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (a : I) (π : ↥(box N) → I) (w z : Site) (t : ℕ) :
    mean G q (π ∘ place N w) (tile t z) a =
      mean G q (π ∘ place N (w+z)) (box (3*t)) a := by
  rw [mean,mean,tile_card,tile,Finset.sum_map]
  refine congrArg (· / ((box (3*t)).card:ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
  have he : place N w (x+z) = place N (w+z) x := by
    simp only [place,add_comm x z,add_assoc]
  exact congrArg (fun y => NonGaussian.Bridge.response G q a (π y)) he

theorem subset_position {q : ↥(box N) → ℝ}
    (hp : ∀ x, cube w (4*s) x → p (π x) = x.val - w)
    (hc : Linear.Clear q w (4*s)) {x : Site} (hx : x ∈ box (3*s)) :
    p (π (place N w x)) = x := by
  have hm := Cut.box_subset (show 3*s ≤ 4*s by omega) hx
  have he := place_eq hc.room x hm
  have hy : cube w (4*s) (place N w x) := by rw [cube,he,add_sub_cancel_left]; exact hm
  rw [hp _ hy,he,add_sub_cancel_left]

theorem subset_injective {q : ↥(box N) → ℝ}
    (hp : ∀ x, cube w (4*s) x → p (π x) = x.val - w)
    (hc : Linear.Clear q w (4*s)) {D : Finset Site} (hD : D ⊆ box (3*s)) :
    Set.InjOn (π ∘ place N w) D := by
  intro x hx y hy he
  exact (subset_position hp hc (hD hx)).symm.trans
    ((congrArg p he).trans (subset_position hp hc (hD hy)))

theorem update [DecidableEq I] (r : Option I → ℝ) (v : ℝ) :
    Function.update r none v = Source.table (r ∘ some) v := by
  funext j
  cases j <;> simp [Source.table]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

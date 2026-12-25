module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Disk

/-! In the radial derivative one label either meets a second label at
its vertex or moves along an edge. The two orientations of the new center
charge both have nonnegative weights, even for a self-loop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} [DecidableEq I] [Fintype E] (g : Graph I E)
variable (c : ℝ) (P : Pay I) (p : XY.Charge I) (l : List I) (a : I)

def move (F : XY.Charge I → List I → ℝ) (e : E) (i : I) : ℝ :=
  F (p / g.charge e) (i::l) + F (p * g.charge e) (i::l)

def terms (F : XY.Charge I → List I → ℝ) : ℝ :=
  (l.count a : ℝ) * F p (l.erase a) +
    ∑ e, g.coupling e * pair a (move g p l F e) (g.left e) (g.right e)

omit [DecidableEq I] in
private theorem move_insert (u : I → Circle) (x y : I → ℝ) (e : E) (i : I) :
    move g p l (fun q m => insert g c P q m u x y) e i =
      2 * re (u (g.left e) / u (g.right e)) * x i * insert g c P p l u x y := by
  have he := real_add_pair (p u) (g.charge e u) 1
  simp only [mul_one] at he
  change re (p u / g.charge e u) * (x i * word x l) * cost g c P u x y +
    re (p u * g.charge e u) * (x i * word x l) * cost g c P u x y =
      2 * re (g.charge e u) * x i * (re (p u) * word x l * cost g c P u x y)
  rw [← add_mul,← add_mul,he]
  ring

theorem dx_terms (u : I → Circle) (x y : I → ℝ) : dx g c P p l a u x y =
    terms g p l a (fun q m => insert g c P q m u x y) := by
  rw [dx,terms,drift,Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
  unfold pair
  rw [move_insert,move_insert]
  ring

variable [Fintype I]

private theorem integral_terms (F : XY.Charge I → List I → Sample I → ℝ)
    (hi : ∀ q m, Integrable (F q m) (law I)) :
    (∫ z, terms g p l a (fun q m => F q m z) ∂law I) =
      terms g p l a (fun q m => ∫ z, F q m z ∂law I) := by
  have hm (e : E) (i : I) :
      Integrable (fun z => move g p l (fun q m => F q m z) e i) (law I) :=
    (hi _ _).add (hi _ _)
  have he (e : E) : Integrable (fun z => g.coupling e * pair a
      (move g p l (fun q m => F q m z) e) (g.left e) (g.right e)) (law I) :=
    (((hm e (g.right e)).const_mul _).add ((hm e (g.left e)).const_mul _)).const_mul _
  rw [show (fun z => terms g p l a (fun q m => F q m z)) = fun z =>
    (l.count a : ℝ) * F p (l.erase a) z + ∑ e, g.coupling e * pair a
      (move g p l (fun q m => F q m z) e) (g.left e) (g.right e) from rfl,
    integral_add ((hi _ _).const_mul _) (integrable_finsetSum _ fun e _ => he e),
    integral_const_mul,integral_finsetSum _ (fun e _ => he e),terms]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [integral_const_mul]
  unfold pair
  rw [integral_add ((hm e (g.right e)).const_mul _) ((hm e (g.left e)).const_mul _),
    integral_const_mul,integral_const_mul]
  unfold move
  rw [integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _)]

theorem read_deriv (r : I → ℝ) :
    HasDerivAt (fun t : ℝ => read g c P (r + t • Pi.single a 1) p (a::l))
      (r a * terms g p l a (read g c P r)) 0 := by
  have h := disk_deriv r a (insert g c P p l) (dx g c P p l a) (dy g c P p l a)
    (insert_cont g c P p l) (dx_cont g c P p l a) (dy_cont g c P p l a)
    (insert_deriv a g c P p l)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · refine congrArg (r a * ·) ?_
    simp only [dx_terms]
    exact integral_terms g p l a (fun q m z =>
      insert g c P q m z.1 (first r z) (second r z)) (fun q m => integrable_insert g c P q m r)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [insert,word,List.map_cons,List.prod_cons]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step
end

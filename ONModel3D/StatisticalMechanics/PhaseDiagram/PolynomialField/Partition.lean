module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Domination

/-! The scalar label partition in embedding/polynomial.md, lines 75–83.
The dyadic dissemination argument already handles a single label as a
field with one component. Constant labels give exactly the unshifted kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open StatMech.FrontierA Periodic

variable {N : ℕ+} {k : ℕ} (K : ℝ → Spin N → Spin N → ℝ)

def weight (g : DyadicTorus k → ℝ) (η : Config N k) : ℝ :=
  ∏ x, ∏ j : Fin 3, K (g x - g (x + isingTorusStep j)) (η x) (η (x + isingTorusStep j))

def partition (g : DyadicTorus k → ℝ) : ℝ :=
  ∫ η, weight K g η ∂spinProduct N (DyadicTorus k)

theorem continuous_weight
    (hc : ∀ u, Continuous (Function.uncurry (K u))) (g : DyadicTorus k → ℝ) :
    Continuous (weight K g) :=
  continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ =>
    (hc (g x - g (x + isingTorusStep j))).comp
      (f := fun η : Config N k => (η x,η (x + isingTorusStep j)))
      ((continuous_apply x).prodMk (continuous_apply (x + isingTorusStep j)))

theorem partition_translate (g : DyadicTorus k → ℝ) (t : DyadicTorus k) :
    partition K (isingTorusTranslateField t g) = partition K g := by
  unfold partition
  rw [← integral_spinProduct_reindex (Equiv.addRight t)
    (weight K (isingTorusTranslateField t g))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  unfold weight
  refine Fintype.prod_equiv (Equiv.addRight t) _ _ fun x => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  change K (g (x + t) - g (x + isingTorusStep j + t)) (η (x + t))
    (η (x + isingTorusStep j + t)) = K (g (x + t) - g (x + t + isingTorusStep j))
      (η (x + t)) (η (x + t + isingTorusStep j))
  rw [add_right_comm x t]

theorem partition_const (k : ℕ) (c : ℝ) :
    partition K (fun _ : DyadicTorus k => c) = partition K (0 : DyadicTorus k → ℝ) := by
  simp only [partition,weight,Pi.zero_apply,sub_self]

theorem partition_le_of_reflection
    (hr : ∀ (i : Fin 3) (g : DyadicTorus k → ℝ), 2 * partition K g ≤
      partition K (isingTorusPolarizeLower i g) + partition K (isingTorusPolarizeUpper i g))
    (g : DyadicTorus k → ℝ) :
    partition K g ≤ partition K (0 : DyadicTorus k → ℝ) := by
  let Z : Fields 1 k → ℝ := fun h => partition K (h 0)
  have hp : Dissemination.Polarizes Z := polarizes_of_unshifted
    (N := 1) (fun h t => partition_translate K (h 0) t) (fun i h => hr i (h 0))
  exact Dissemination.le_zero_shift hp (fun c => partition_const K k (c 0)) (fun _ => g)

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end

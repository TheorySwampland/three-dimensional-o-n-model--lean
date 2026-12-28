module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Fiber

/-! Pointwise action on a square fiber and domination of every
bounded local preparation by its reference vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Cross.Plane (State)

theorem on_products {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hh : 1 ≤ h) {A B : State →L[ℝ] E}
    (he : ∀ U : Exterior h, ∀ x, A (attach U x) = B (attach U x)) (z : State) :
    A z = B z := by
  have hd := dense_family (x := fun i : Exterior h × Square.Space h => attach i.1 i.2)
    (products_total hh)
  refine hd.induction_on (p := fun v => A v = B v) z (isClosed_eq A.continuous B.continuous)
    fun p => ?_
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,he]

theorem action (hh : 1 ≤ h) (T : Square.Map h) (v : State) :
    fiber hh ((extension hh).act T v) = T.compLpL 2 vacuum (fiber hh v) := by
  let R := (fiber hh).toContinuousLinearMap
  refine on_products hh (A := R.comp ((extension hh).act T))
    (B := (T.compLpL 2 vacuum).comp R) ?_ v
  intro U x
  change fiber hh ((extension hh).act T (attach U x)) = T.compLpL 2 vacuum (fiber hh (attach U x))
  rw [intertwines hh U T x,fiber_attach,fiber_attach]
  apply Lp.ext
  filter_upwards [sectionOf_ae U x,sectionOf_ae U (T x),T.coeFn_compLpL (sectionOf U x)]
    with σ hx hy he
  rw [hy,he,hx,map_smul]

theorem action_ae (hh : 1 ≤ h) (T : Square.Map h) (v : State) :
    ∀ᵐ σ ∂vacuum, fiber hh ((extension hh).act T v) σ = T (fiber hh v σ) := by
  rw [action]
  exact T.coeFn_compLpL _

theorem action_le (hh : 1 ≤ h) {T : Square.Map h} {C : ℝ} (ht : ‖T‖ ≤ C) (v : State) :
    ∀ᵐ σ ∂vacuum, ‖fiber hh ((extension hh).act T v) σ‖ ≤ C * ‖fiber hh v σ‖ := by
  filter_upwards [action_ae hh T v] with σ he
  rw [he]
  exact T.le_of_opNorm_le ht _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Arrow

/-! The moving half-edge closes at its partner or takes one
more jump. In the latter case the number of available copies has
decreased by one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open StatisticalMechanics.PhaseDiagram.XY.Current (Arrow)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (g : Graph I E) (B S : I → Prop) (c : Fin 2) (x a : I) (k : ℕ) (n : Config E)

theorem alloc (p : I → ℝ) :
    (base g n c x a : ℝ≥0∞) * share g B S c x a k n p =
      (if x = a then share g B S c x a k n p else 0) +
        ∑ u : Arrow E with g.tail u = a,
          (n c u.1 : ℝ≥0∞) * share g B S c x a k n p := by
  rw [base,Nat.cast_add,degree_sum,add_mul,Finset.sum_mul,add_comm]
  split <;> simp

theorem stop (p : I → ℝ) :
    (∑' n, if x = a then share g B S c x a k n p else 0) ≤
      if x = a then vacuum g B S p else 0 := by
  by_cases he : x = a
  · subst a
    simp only [ite_true,vacuum]
    refine tsum_le_tsum fun n => ?_
    unfold share
    split
    · rename_i h
      rw [ite_eq_left h.2.1,release_end]
    exact zero_le
  simp [he]

theorem route (p : I → ℝ) :
    (∑' n : Config E, (base g n c x a : ℝ≥0∞) * share g B S c x a (k+1) n p) ≤
      (if x = a then vacuum g B S p else 0) +
        ∑ j, ENNReal.ofReal (g.jump a j) * active g B S c x j k p := by
  simp only [alloc,tsum_add,Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine add_le_add (stop g B S c x a _ p) ?_
  rw [arrow_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← (Finset.mem_filter.mp hu).2]
  exact arrow_le g B S c x k u p

theorem step {q : I → ℝ} (hq : 0 ≤ q) :
    active g B S c x a (k+1) q ≤
      primitive a (fun p => (if x = a then vacuum g B S p else 0) +
        ∑ j, ENNReal.ofReal (g.jump a j) * active g B S c x j k p) q := by
  rw [active_eq g B S c x a _ hq]
  exact lintegral_mono fun _ => route g B S c x a k _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

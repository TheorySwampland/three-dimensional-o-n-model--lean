module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Pairing
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Field
import Mathlib.Tactic.Ring

/-! The displacement in the original replica is linear in all the input velocities.
Move the spatial pairing through this linear map before integrating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica orientation displacement)
open Coordinate (encode)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {F v g : (ι → ℝ) → ι → ℝ} {G : ℝ}

/-- The tangent direction at the original copy paired with the velocity at copy `a`. -/
def contribution (F v : E → E) (x : Stack κ ι) (a : Option κ) : ℝ :=
  ∑ i, F (replica x none) i * v (replica x a) i

theorem integrable_contribution (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hv : Measurable v) (hG : ∀ x i, |v x i| ≤ G) (a : Option κ) :
    Integrable (fun u => contribution F v u.1 a) (law μ b σ) := by
  refine integrable_finsetSum _ fun i _ => (integrable_replica b hσ none (hF i)).mul_bdd
    (c := G) ?_ (ae_of_all _ fun u => hG _ _)
  have hm : Measurable (fun u : Sample κ ι => v (replica u.1 a) i) :=
    (measurable_pi_apply i).comp (hv.comp ((measurable_replica a).comp measurable_fst))
  exact hm.aestronglyMeasurable

variable [DecidableEq ι]

theorem displacement_pair_eq (F g : E → E) (L : Matrix (Option κ) (Option κ) ℝ)
    (s r : ℝ) (d : E) (x : Stack κ ι) :
    (∑ i, F (replica x none) i *
      displacement L s g (encode r (fun p => d p.2) x) (none, i)) =
      (L.mulVec (orientation s • contribution F (g ∘ encode r d) x)) none := by
  simp only [Linear.displacement_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    contribution, Finset.mul_sum, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  have he : replica (encode r (fun p => d p.2) x) a = encode r d (replica x a) := rfl
  rw [he]
  ring

theorem integrable_displacement_pair (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (L : Matrix (Option κ) (Option κ) ℝ) (s : ℝ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (r : ℝ) (d : E) :
    Integrable (fun u => ∑ i, F (replica u.1 none) i *
      displacement L s g (encode r (fun p => d p.2) u.1) (none, i)) (law μ b σ) := by
  have hi := integrable_contribution b hσ hF (hg.comp (Coordinate.measurable_encode r d))
    (G := G) (fun x i => hG _ i)
  simp only [displacement_pair_eq, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  exact integrable_finsetSum _ fun a _ => ((hi a).const_mul _).const_mul _

theorem integral_displacement_pair (b : κ → Bool) (hσ : 0 < σ)
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (L : Matrix (Option κ) (Option κ) ℝ) (s : ℝ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (r : ℝ) (d : E) :
    (∫ u, ∑ i, F (replica u.1 none) i *
      displacement L s g (encode r (fun p => d p.2) u.1) (none, i) ∂law μ b σ) =
      (L.mulVec (orientation s • fun a =>
        ∫ u, contribution F (g ∘ encode r d) u.1 a ∂law μ b σ)) none := by
  have hi := integrable_contribution b hσ hF (hg.comp (Coordinate.measurable_encode r d))
    (G := G) (fun x i => hG _ i)
  simp only [displacement_pair_eq, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun a _ => ((hi a).const_mul _).const_mul _]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end

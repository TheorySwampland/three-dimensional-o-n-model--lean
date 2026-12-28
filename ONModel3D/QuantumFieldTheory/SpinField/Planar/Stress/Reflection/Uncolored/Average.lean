module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Sign
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrating the two sign systems

An independent fair sign for each possible cluster representative is
combined with the free signs in the complement of the observed set.
The resulting sum counts each complete sign assignment equally often.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison StatisticalMechanics.PhaseDiagram MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (S : Finset V) (x y : E → V)

theorem merge_sum [Fintype V] (F : (V → Bool) → ℝ) :
    (∑ b, ∑ c, F (merge S b c)) = (Fintype.card (V → Bool) : ℝ) * ∑ b, F b := by
  let f (p : (V → Bool) × (V → Bool)) := (merge S p.1 p.2, merge S p.2 p.1)
  have hf : Function.Involutive f := by
    intro p
    ext i <;> by_cases hi : i ∈ S <;> simp [f, merge, hi]
  have he := Equiv.sum_comp (hf.toPerm) (fun p => F p.1)
  simpa only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, f, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum] using he

variable [Fintype E] (T : Finset V) (J : E → ℝ)

/-- A horizontal profile and a vertical profile, with a source on `T`. -/
def plane (a b : V → ℝ) (t : ℝ) (p : (V → ℝ) × (V → ℝ)) : ℝ :=
  Real.exp (interaction x y J (fix S a p.1)) *
    (Real.exp (interaction x y J (fix S b p.2)) * Real.exp (t * ∑ i ∈ T, p.2 i))

theorem continuous_plane (a b : V → ℝ) (t : ℝ) : Continuous (plane S x y T J a b t) := by
  have hc (d : V → ℝ) : Continuous (fix S d) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ S
    · simp only [fix, ite_eq_left hi]
      exact continuous_const
    · simp only [fix, ite_eq_right hi]
      exact continuous_apply i
  have he : Continuous (interaction x y J) :=
    continuous_finsetSum _ fun e _ =>
      continuous_const.mul ((continuous_apply (x e)).mul (continuous_apply (y e)))
  exact ((he.comp (hc a)).comp continuous_fst).rexp.mul
    (((he.comp (hc b)).comp continuous_snd).rexp.mul
      (continuous_const.mul (continuous_finsetSum T fun i _ =>
        (continuous_apply i).comp continuous_snd)).rexp)

variable [Fintype V] {q : V → V} {S T}

theorem sum_plane (hq : ∀ i ∈ S, q i ∈ S) (hd : Disjoint S T)
    (a b : V → ℝ) (t : ℝ) (u : V → I) :
    (∑ r, ∑ c, ∑ d, plane S x y T J a (labels q b r) t (signedPair u c d)) =
      (Fintype.card (V → Bool) : ℝ) * jointWeight (powers x y (horizontal S))
        (powers x y (vertical S q)) (edges S x y J a) (edges S x y J b + source E T t) u := by
  let M (c : V → Bool) :=
    boltzmann Finset.univ (powers x y (horizontal S)) (edges S x y J a u) c
  let N (d : V → Bool) := boltzmann Finset.univ (powers x y (vertical S q))
    ((edges S x y J b + source E T t) (otherBlock u)) d
  have he (r c d : V → Bool) :
      plane S x y T J a (labels q b r) t (signedPair u c d) = M c * N (merge S r d) := by
    rw [show M c = _ from horizontal_weight S x y J a u c,
      show N (merge S r d) = _ from vertical_weight S x y hq hd J b _ r d t]
    rfl
  have hf (p : E ⊕ V → V → ℕ) (A : Coupling V (E ⊕ V)) (v) :
      partition p A v = ∑ c, boltzmann Finset.univ p (A v) c := by
    simp only [partition, numerator, monomial_zero, mul_one]
  simp only [he, jointWeight, hf]
  rw [Finset.sum_comm]
  change (∑ c, ∑ r, ∑ d, M c * N (merge S r d)) =
    (Fintype.card (V → Bool) : ℝ) * ((∑ c, M c) * ∑ d, N d)
  simp only [← Finset.mul_sum, merge_sum, ← Finset.sum_mul]
  exact mul_left_comm _ _ _

/-- The sum over records before imposing a source, or in the presence
of any fixed source strength. -/
def total (S T : Finset V) (q : V → V) (a b : V → ℝ) (t : ℝ) : ℝ :=
  ∑ r, ∫ η, plane S x y T J a (labels q b r) t (planarCoords η) ∂spinProduct 2 V

theorem total_eq (hq : ∀ i ∈ S, q i ∈ S) (hd : Disjoint S T)
    (a b : V → ℝ) (t : ℝ) :
    signCount V * total x y J S T q a b t =
      (Fintype.card (V → Bool) : ℝ) *
        ∫ u, jointWeight (powers x y (horizontal S)) (powers x y (vertical S q))
          (edges S x y J a) (edges S x y J b + source E T t) u ∂Measure.pi fun _ => amplitudePrior := by
  let W (r : V → Bool) := plane S x y T J a (labels q b r) t
  have hc (r) : Continuous (W r) := continuous_plane _ _ _ _ _ _ _ _
  have hi (r) : Integrable (fun u => ∑ c, ∑ d, W r (signedPair u c d))
      (Measure.pi fun _ => amplitudePrior) :=
    (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
      (hc r).comp (continuous_signedPair _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  change signCount V * (∑ r, ∫ η, W r (planarCoords η) ∂spinProduct 2 V) = _
  rw [Finset.mul_sum]
  simp only [fun r => integral_planar_average (hc r)]
  rw [← integral_finsetSum _ (fun r _ => hi r), ← integral_const_mul]
  exact integral_congr_ae (.of_forall (sum_plane x y J hq hd a b t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end

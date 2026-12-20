module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAverage

/-! The planar weight factors at fixed amplitudes. The unnormalized
moment is the integral of the two conditional sign readings against
the product of the conditional partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (expectation partition_pos)
open scoped unitInterval InnerProductSpace

variable {V E : Type} [Fintype E] {n m : ℕ}
  (x y : E → V) (J : E → ℝ)

def planarWeight (p : (V → ℝ) × (V → ℝ)) : ℝ :=
  Real.exp (∑ e, J e * (p.1 (x e) * p.1 (y e) + p.2 (x e) * p.2 (y e)))

theorem planarWeight_inner (η : V → Spin 2) : planarWeight x y J (planarCoords η) =
    Real.exp (∑ e, J e * ⟪(η (x e)).val,(η (y e)).val⟫_ℝ) := by
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => congrArg (J e * ·) ?_
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  change _ = ∑ i : Fin 2, (η (x e)).val i * star ((η (y e)).val i)
  simp only [Fin.sum_univ_two,star_trivial]
  rfl

theorem planarWeight_signed (u : V → I) (b c : V → Bool) :
    planarWeight x y J (signedPair u b c) =
      signWeight x y J u b * signWeight x y J (otherBlock u) c := by
  simp only [planarWeight,signedPair,mul_add,Finset.sum_add_distrib,Real.exp_add,signWeight]

def planarInsertion (z : Fin n → V) (w : Fin m → V) (p : (V → ℝ) × (V → ℝ)) : ℝ :=
  (∏ i, p.1 (z i)) * (∏ j, p.2 (w j)) * planarWeight x y J p

theorem continuous_planarInsertion (z : Fin n → V) (w : Fin m → V) :
    Continuous (planarInsertion x y J z w) := by
  unfold planarInsertion planarWeight
  fun_prop

variable [Fintype V] [DecidableEq V]

def amplitudeWeight (u : V → I) : ℝ := signPartition x y J u * signPartition x y J (otherBlock u)

theorem signReading_empty (u : V → I) : signReading x y J (Fin.elim0 : Fin 0 → V) u = 1 := by
  simp only [signReading,Finset.univ_eq_empty,Finset.prod_empty,sitePower,Finset.sum_empty,
    one_mul,expectation]
  exact div_self (partition_pos _ _ _).ne'

theorem sum_planarInsertion (z : Fin n → V) (w : Fin m → V) (u : V → I) :
    (∑ b, ∑ c, planarInsertion x y J z w (signedPair u b c)) =
      signReading x y J z u * signReading x y J w (otherBlock u) * amplitudeWeight x y J u := by
  rw [amplitudeWeight,mul_mul_mul_comm,← sum_signReading,← sum_signReading,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [planarInsertion,planarWeight_signed,mul_mul_mul_comm]
  rfl

omit [DecidableEq V] in
def planarMoment (z : Fin n → V) (w : Fin m → V) : ℝ :=
  ∫ η, planarInsertion x y J z w (planarCoords η) ∂spinProduct 2 V

theorem integral_planarMoment (z : Fin n → V) (w : Fin m → V) :
    signCount V * planarMoment x y J z w =
      ∫ u, signReading x y J z u * signReading x y J w (otherBlock u) * amplitudeWeight x y J u
        ∂Measure.pi fun _ => amplitudePrior := by
  rw [planarMoment,integral_planar_average (continuous_planarInsertion x y J z w)]
  simp only [sum_planarInsertion]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end

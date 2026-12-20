module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignResponse
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeCoupling

/-! Conditional Ising blocks for planar spins. The ferromagnetic
couplings are multiplied by the lengths at both endpoints. The
coordinate product includes those same lengths at all marked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def bondPower (x y : E → V) (e : E) : V → ℕ := Pi.single (x e) 1 + Pi.single (y e) 1

def sitePower (z : Fin n → V) : V → ℕ := ∑ i, Pi.single (z i) 1

theorem sign_single (i : V) (ω : V → Bool) : monomial (Pi.single i 1) ω = sign (ω i) := by
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,pow_zero]
  · simp

theorem sign_bond (x y : E → V) (e : E) (ω : V → Bool) :
    monomial (bondPower x y e) ω = sign (ω (x e)) * sign (ω (y e)) := by
  rw [bondPower,monomial_add,sign_single,sign_single]

theorem sign_sites (z : Fin n → V) (ω : V → Bool) :
    monomial (sitePower z) ω = ∏ i, sign (ω (z i)) := by
  simp only [sitePower,monomial_sum,sign_single]

variable [Fintype E] (x y : E → V) (J : E → ℝ)

def signPartition (u : V → I) : ℝ :=
  numerator Finset.univ (bondPower x y) (bondStrength x y J u) 0

def signReading (z : Fin n → V) (u : V → I) : ℝ :=
  (∏ i, radius u (z i)) *
    expectation Finset.univ (bondPower x y) (bondStrength x y J u) (sitePower z)

theorem continuous_sign_numerator (p : V → ℕ) : Continuous fun u =>
    numerator Finset.univ (bondPower x y) (bondStrength x y J u) p := by
  unfold numerator boltzmann
  refine continuous_finsetSum _ fun ω _ => Continuous.mul_const ?_ _
  apply Continuous.rexp
  exact continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp (continuous_bondStrength x y J)).mul_const _

theorem signPartition_pos (u : V → I) : 0 < signPartition x y J u :=
  partition_pos _ _ _

theorem sign_block (hJ : 0 ≤ J) : BlockPartition (signPartition x y J) := by
  refine ⟨continuous_sign_numerator x y J 0,signPartition_pos x y J,?_⟩
  intro u v
  exact sign_partition_lattice (bondPower x y) (bondStrength_nonneg x y hJ _)
    (monotone_bondStrength x y hJ inf_le_left) (monotone_bondStrength x y hJ inf_le_right)
    (bondStrength_lattice x y hJ u v)

theorem continuous_signReading (z : Fin n → V) : Continuous (signReading x y J z) :=
  (continuous_finsetProd _ fun i _ => continuous_radius (z i)).mul
    ((continuous_sign_numerator x y J (sitePower z)).div (continuous_sign_numerator x y J 0)
      fun u => (signPartition_pos x y J u).ne')

theorem monotone_signReading (hJ : 0 ≤ J) (z : Fin n → V) : Monotone (signReading x y J z) := by
  intro u v huv
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun i _ => radius_nonneg u (z i)) (fun i _ => radius_mono huv (z i)))
    (sign_expectation_mono _ (bondStrength_nonneg x y hJ u)
      (monotone_bondStrength x y hJ huv) _)
    (sign_expectation_nonneg _ (bondStrength_nonneg x y hJ u) _)
    (Finset.prod_nonneg fun i _ => radius_nonneg v (z i))

def signedCoordinate (u : V → I) (ω : V → Bool) (i : V) : ℝ := radius u i * sign (ω i)

def signWeight (u : V → I) (ω : V → Bool) : ℝ :=
  Real.exp (∑ e, J e * (signedCoordinate u ω (x e) * signedCoordinate u ω (y e)))

theorem signWeight_eq (u : V → I) (ω : V → Bool) :
    signWeight x y J u ω = boltzmann Finset.univ (bondPower x y) (bondStrength x y J u) ω := by
  unfold signWeight boltzmann
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sign_bond,bondStrength,signedCoordinate,signedCoordinate]
  ring

theorem sum_signWeight (u : V → I) : ∑ ω, signWeight x y J u ω = signPartition x y J u := by
  simp only [signWeight_eq,signPartition,numerator,monomial_zero,mul_one]

theorem sum_signReading (z : Fin n → V) (u : V → I) :
    (∑ ω, (∏ i, signedCoordinate u ω (z i)) * signWeight x y J u ω) =
      signReading x y J z u * signPartition x y J u := by
  rw [signReading,expectation,mul_assoc,signPartition,div_mul_cancel₀ _ (partition_pos _ _ _).ne']
  simp only [numerator,sign_sites,Finset.mul_sum,signedCoordinate,Finset.prod_mul_distrib,
    signWeight_eq]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end

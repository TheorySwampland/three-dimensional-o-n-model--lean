module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude
import Mathlib.Tactic.Ring

/-! Conditional sign sums in longitudinal-zero/short.md, line 15 and
os/vector/shear.md, lines 51–62. Local changes of sign preserve the whole
orbit, including all multiplicities at zeros. The resulting edge couplings
are nonnegative, so the first Griffiths inequality applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open Critical.AxialComparison (adjustSign adjustSign_apply bondPower sign_bond sign_single)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    (π : Site →+ T) {β : ℝ}

def orbitPair (β : ℝ) (r : T → ℝ) (a b : T) : ℝ :=
  ∑ ξ : T → Bool, (r a * sign (ξ a)) * (r b * sign (ξ b)) *
    Real.exp (β * ∑ x, ∑ d : Fin 3, (r x * sign (ξ x)) *
      (r (x + π (Pi.single d 1)) * sign (ξ (x + π (Pi.single d 1)))))

theorem orbitPair_abs (β : ℝ) (r : T → ℝ) (a b : T) :
    orbitPair π β (fun x => |r x|) a b = orbitPair π β r a b := by
  let e : Equiv.Perm (T → Bool) := Equiv.piCongrRight fun x => adjustSign (r x)
  unfold orbitPair
  refine Fintype.sum_equiv e _ _ fun ξ => ?_
  simp only [adjustSign_apply]
  rfl

theorem orbitPair_nonneg (hβ : 0 ≤ β) (r : T → ℝ) (a b : T) :
    0 ≤ orbitPair π β r a b := by
  let x : T × Fin 3 → T := Prod.fst
  let y (e : T × Fin 3) := e.1 + π (Pi.single e.2 1)
  let k (e : T × Fin 3) := β * (|r (x e)| * |r (y e)|)
  have hk (e) (_ : e ∈ Finset.univ) : 0 ≤ k e :=
    mul_nonneg hβ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have he (ξ : T → Bool) : boltzmann Finset.univ (bondPower x y) k ξ =
      Real.exp (β * ∑ i, ∑ d : Fin 3, (|r i| * sign (ξ i)) *
        (|r (i + π (Pi.single d 1))| * sign (ξ (i + π (Pi.single d 1))))) := by
    unfold boltzmann
    apply congrArg Real.exp
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sign_bond]
    simp only [k, x, y]
    ring
  rw [← orbitPair_abs π β r a b]
  refine (mul_nonneg (mul_nonneg (abs_nonneg (r a)) (abs_nonneg (r b)))
    (numerator_nonneg _ (bondPower x y) k hk (Pi.single a 1 + Pi.single b 1))).trans_eq ?_
  rw [numerator, Finset.mul_sum, orbitPair]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [he, monomial_add, sign_single, sign_single]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
end

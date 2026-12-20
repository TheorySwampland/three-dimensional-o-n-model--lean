module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignOrbit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DoubleFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import Mathlib.Tactic.Ring

/-! The two conditional sign systems of longitudinal-zero/short.md, line 15.
Each edge separates into the two chosen coordinates and an invariant
remainder. Summing over all sign choices yields two ferromagnetic pair sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {T : Type}

def fourSigns (i j : Fin N) (a b : T) (η : T → Spin N) : ℝ :=
  (η a).val i * (η a).val j * (η b).val i * (η b).val j

theorem continuous_fourSigns (i j : Fin N) (a b : T) : Continuous (fourSigns i j a b) := by
  have hc (x : T) (k : Fin N) : Continuous (fun η : T → Spin N => (η x).val k) :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  exact (((hc a i).mul (hc a j)).mul (hc b i)).mul (hc b j)

private theorem flipSites_inner (hij : i ≠ j) (ξ ζ : T → Bool) (η : T → Spin N) (x y : T) :
    ⟪(flipSites i j ξ ζ η x).val, (flipSites i j ξ ζ η y).val⟫_ℝ =
      (η x).val i * sign (ξ x) * ((η y).val i * sign (ξ y)) +
        ((η x).val j * sign (ζ x) * ((η y).val j * sign (ζ y)) +
          ∑ k ∈ (Finset.univ.erase i).erase j, (η x).val k * (η y).val k) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
  simp only [flipSites, doubleFlip_first hij, doubleFlip_second hij]
  refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_))
  obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
  simp only [doubleFlip_other (Finset.mem_erase.mp hki).1 hkj]

variable [AddCommGroup T] [Fintype T] [DecidableEq T] (π : Site →+ T) {β : ℝ}

theorem orbit_four_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (η : T → Spin N) (a b : T) :
    0 ≤ ∑ ξ : T → Bool, ∑ ζ : T → Bool, fourSigns i j a b (flipSites i j ξ ζ η) *
      torusWeight β π (flipSites i j ξ ζ η) := by
  let y (x : T) (d : Fin 3) := x + π (Pi.single d 1)
  let r (k : Fin N) (x : T) := (η x).val k
  let E (k : Fin N) (ξ : T → Bool) :=
    ∑ x, ∑ d : Fin 3, r k x * sign (ξ x) * (r k (y x d) * sign (ξ (y x d)))
  let H := ∑ x, ∑ d : Fin 3, ∑ k ∈ (Finset.univ.erase i).erase j, r k x * r k (y x d)
  have he (ξ ζ : T → Bool) :
      torusWeight β π (flipSites i j ξ ζ η) =
        Real.exp (β * E i ξ) * (Real.exp (β * E j ζ) * Real.exp (β * H)) := by
    simp only [torusWeight, torusEnergy, flipSites_inner hij, Finset.sum_add_distrib,
      mul_add, Real.exp_add]
    rfl
  refine (mul_nonneg (orbitPair_nonneg π hβ (r i) a b)
    (mul_nonneg (orbitPair_nonneg π hβ (r j) a b) (Real.exp_pos (β * H)).le)).trans_eq ?_
  rw [orbitPair, orbitPair, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [he]
  simp only [fourSigns, flipSites, doubleFlip_first hij, doubleFlip_second hij, E, y, r]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
end

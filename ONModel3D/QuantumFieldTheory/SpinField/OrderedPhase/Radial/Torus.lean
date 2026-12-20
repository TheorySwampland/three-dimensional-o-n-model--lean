module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import Mathlib.Tactic.Linarith

/-! The two directional blocks on the periodic graph in continuity/small.md,
lines 25, 35 and 68–70. A tilt on one bond changes only its first coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Critical.Activation
open scoped InnerProductSpace

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {V E : Type} {β p q δ : ℝ}

theorem proj_add_compl (A : Finset (Fin N)) (s t : Spin N) :
    proj A s t + proj Aᶜ s t = ⟪s.val, t.val⟫_ℝ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    proj, proj, Finset.sum_add_sum_compl]

theorem Graph.exists_perturb [Fintype V] [Fintype E] (S : Graph V E) (e : E)
    (he : 0 ≤ S.J e + δ) :
    ∃ R : Graph V E, ∀ z, R.boltzmann z =
      S.boltzmann z * Real.exp (δ * left (S.x e) (S.y e) z) := by
  classical
  let J (b : E) := S.J b + if b = e then δ else 0
  have hJ : 0 ≤ J := by
    intro b
    by_cases hb : b = e
    · subst b
      simpa only [J, ite_true, Pi.zero_apply] using he
    · simpa only [J, ite_eq_right hb, add_zero, Pi.zero_apply] using S.hJ b
  have hsum (F : E → ℝ) :
      (∑ b, J b * F b) = (∑ b, S.J b * F b) + δ * F e := by
    simp [J, add_mul, Finset.sum_add_distrib, ite_mul]
  refine ⟨{ S with J := J, hJ := hJ }, fun z => ?_⟩
  simp only [Graph.boltzmann, ← Real.exp_add, Finset.sum_add_distrib, hsum]
  rw [add_right_comm _ (δ * _), add_right_comm _ (δ * _)]

variable (D : Split A i j) [AddCommGroup V] (π : Site →+ V)

def torusGraph (hβ : 0 ≤ β) (hp : 0 ≤ p) (hq : 0 ≤ q) : Graph V (V × Fin 3) where
  x e := e.1
  y e := e.1 + π (Pi.single e.2 1)
  J _ := β
  K _ := β
  h _ := p
  g _ := q
  hJ _ := hβ
  hK _ := hβ
  hh _ := hp
  hg _ := hq

variable [Fintype V]

theorem torusGraph_boltzmann (hβ : 0 ≤ β) (hp : 0 ≤ p) (hq : 0 ≤ q) (η : V → Spin N) :
    (torusGraph π hβ hp hq).boltzmann (D.coord ∘ η) =
      torusWeight β π η * Real.exp (p * total i η + q * total j η) := by
  rw [Graph.boltzmann, torusWeight, ← Real.exp_add]
  simp only [torusGraph, left, right, spin, Function.comp_apply, D.left, D.right, D.fst,
    D.snd, ← mul_add, proj_add_compl, torusEnergy, total, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem density_of_boltzmann (p : ℝ) (S : Graph V (V × Fin 3))
    (w : (V → Spin N) → ℝ)
    (hw : ∀ η, S.boltzmann (D.coord ∘ η) =
      torusWeight β π η * Real.exp (p * total i η) * w η) :
    ∃ c, Density D S (fieldLaw β π i p).toMeasure w c := by
  refine ⟨(torusPartition N β π * fieldFactor β π i p)⁻¹,
    inv_pos.mpr (mul_pos (torusPartition_pos _ _ _) (fieldFactor_pos _ _ _ _)), ?_⟩
  intro H _
  rw [integral_fieldLaw, integral_torusLaw, div_div, ← div_eq_inv_mul]
  refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  simp only [hw]
  ac_rfl

theorem field_density (hβ : 0 ≤ β) (hp : 0 ≤ p) :
    ∃ c, Density D (torusGraph π hβ hp le_rfl) (fieldLaw β π i p).toMeasure 1 c := by
  refine density_of_boltzmann D π p _ _ fun η => ?_
  rw [torusGraph_boltzmann, zero_mul, add_zero, Pi.one_apply, mul_one]

theorem bond_density (hβ : 0 ≤ β) (hp : 0 ≤ p) (e : V × Fin 3) (hδ : |δ| < β/2) :
    ∃ (S : Graph V (V × Fin 3)) (c : ℝ), Density D S (fieldLaw β π i p).toMeasure
      (fun η => Real.exp (δ * proj A (η e.1) (η (e.1 + π (Pi.single e.2 1))))) c := by
  have he : 0 ≤ (torusGraph π hβ hp le_rfl).J e + δ := by
    change 0 ≤ β + δ
    linarith [(abs_lt.mp hδ).1]
  obtain ⟨S, hS⟩ := (torusGraph π hβ hp le_rfl).exists_perturb e he
  refine ⟨S, density_of_boltzmann D π p S _ fun η => ?_⟩
  rw [hS, torusGraph_boltzmann, zero_mul, add_zero, left, Function.comp_apply,
    Function.comp_apply, D.left]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end

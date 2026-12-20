module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Oblique

/-! Nonnegative oblique fields for the radial readings of continuity/small.md,
lines 25–35 and embedding/association/rank.md, lines 96–100. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Activation (fieldLaw quotient total)
open Critical.Charge (axisSum continuous_axisSum)
open Longitudinal (oblique measurePreserving_fieldLaw_oblique)

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {β p c d : ℝ}

theorem oblique_density {V : Type} [AddCommGroup V] [Fintype V]
    (D : Split A i j) (π : Site →+ V) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (hij : i ≠ j) (hcd : c^2 + d^2 = 1) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ (S : Graph V (V × Fin 3)) (C : ℝ), Density D S
      ((fieldLaw β π i p).toMeasure.map (fun η v => rotateSpin (oblique hij hcd) (η v))) 1 C := by
  rw [(measurePreserving_fieldLaw_oblique β π p hij hcd).map_eq]
  let G (η : V → Spin N) := axisSum i (fun _ => p*c) η + axisSum j (fun _ => p*d) η
  have hG : Continuous G :=
    (continuous_axisSum i (fun _ => p*c)).add (continuous_axisSum j (fun _ => p*d))
  let Z := ∫ η, Real.exp (G η) ∂(torusLaw N β π).toMeasure
  have hZ : 0 < Z :=
    integral_exp_pos (hG.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine ⟨torusGraph π hβ (mul_nonneg hp hc) (mul_nonneg hp hd),
    (torusPartition N β π * Z)⁻¹, inv_pos.mpr (mul_pos (torusPartition_pos _ _ _) hZ), ?_⟩
  intro H _
  simp only [integral_tilted, Pi.one_apply, one_mul, smul_eq_mul, div_mul_eq_mul_div,
    integral_div]
  rw [integral_torusLaw, div_div, ← div_eq_inv_mul]
  refine congrArg (· / _) (integral_congr_ae (Eventually.of_forall fun η => ?_))
  simp only [torusGraph_boltzmann, total, axisSum, Finset.mul_sum]
  ac_rfl

theorem associated_of_oblique {ν : ProbabilityMeasure (SpinConfiguration N)} {r : Spin N → ℝ}
    (hν : Face.IsMaximal β i ν) (hβ : 0 < β) (hij : i ≠ j) (hcd : c^2 + d^2 = 1)
    (hr : Continuous r)
    (ha : ∀ᶠ m : ℕ in atTop, Associated ((fieldLaw β (quotient (m^2)) i (1/m)).toMeasure.map
      (fun η v => rotateSpin (oblique hij hcd) (η v))) r) :
    Associated ν.toMeasure (r ∘ rotateSpin (oblique hij hcd)) := by
  have hR := (rotateSpin (oblique hij hcd)).continuous
  refine @Associated.of_axis N β i ν _ hν hβ (hr.comp hR) ?_
  filter_upwards [ha] with m hm
  exact (associated_map_iff (fieldLaw β (quotient (m^2)) i (1/m)).toMeasure hR hr).mp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

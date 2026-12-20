module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Distance

/-! Weighted association in the periodic approximation of an axial
state. Either orientation of a lattice bond gives the same local tilt,
as used in continuity/small.md, lines 68–75. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open Critical.Activation (fieldLaw quotient)

variable {N : ℕ+} {β : ℝ} {x : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {w H G : SpinConfiguration N → ℝ}

theorem Positive.of_periodic (hν : Face.IsMaximal β x ν) (hβ : 0 < β)
    (hw : Continuous w) (hH : Continuous H) (hG : Continuous G)
    (hp : ∀ᶠ m : ℕ in atTop, Positive (fieldLaw β (quotient (m^2)) x (1/m)).toMeasure
      (fun η => w (η ∘ quotient (m^2))) (fun η => H (η ∘ quotient (m^2)))
      (fun η => G (η ∘ quotient (m^2)))) : Positive ν.toMeasure w H G := by
  refine Positive.of_tendsto (tendsto_axis hν hβ) hw hH hG ?_
  filter_upwards [hp] with m hm
  exact (positive_map_iff (fieldLaw β (quotient (m^2)) x (1/m)).toMeasure
    (continuous_extendPeriod N (quotient (m^2))) hw hH hG).mpr hm

theorem neighbor_density {A : Finset (Fin N)} {i j : Fin N}
    {V : Type} [AddCommGroup V] [Fintype V] {p δ : ℝ} {k l : Site}
    (D : Split A i j) (π : Site →+ V) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (hkl : Neighbors k l) (hδ : |δ| < β/2) :
    ∃ (S : Graph V (V × Fin 3)) (c : ℝ), Density D S (fieldLaw β π i p).toMeasure
      (fun η => Real.exp (δ * proj A (η (π k)) (η (π l)))) c := by
  obtain ⟨d, hd | hd⟩ := hkl
  · simp only [hd, map_add]
    exact bond_density D π hβ hp (π k, d) hδ
  · have he (η : V → Spin N) :
        proj A (η (π k)) (η (π l)) = proj A (η (π l)) (η (π k)) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [he]
    simp only [hd, map_add]
    exact bond_density D π hβ hp (π l, d) hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end

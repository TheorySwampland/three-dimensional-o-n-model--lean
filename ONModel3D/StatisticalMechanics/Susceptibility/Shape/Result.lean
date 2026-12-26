module

public import ONModel3D.StatisticalMechanics.Susceptibility.Shape.Convex
public import ONModel3D.StatisticalMechanics.Susceptibility.Shape.Reference
public import ONModel3D.StatisticalMechanics.Susceptibility.Prism.Time
public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Supremum

/-! The ordered pair of pressure limits and the convex conjugate, with
one linear lower bound uniform over a positive temperature interval. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem pressure_pair (hβ : 0 ≤ β) (hij : i ≠ j)
    (hs : ∀ d : ℝ, ∃ C : ℝ, Pressure.Linear (Pressure.gain β hij 0) d C) :
    IsPressurePair β i j (Pressure.gain β hij 0) (Pressure.dual (Pressure.gain β hij 0)) := by
  refine ⟨Prism.real_pos hβ hij, fun μ => ?_, Dual.lub hs⟩
  exact ⟨fun L => Pressure.sectionLog β hij 0 μ (L + 3) - Pressure.sectionLog β hij 0 0 (L + 3),
    Prism.time hβ hij μ, Section.tendsto_prism hβ hij 0 μ⟩

theorem bound (hij : i ≠ j) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ β ∈ Set.Icc b B,
      let g := Pressure.gain β hij 0
      IsPressurePair β i j g (Pressure.dual g) ∧ Pressure.Shape B g ∧ Pressure.Linear g 1 A ∧
        (∀ d : ℝ, ∃ C : ℝ, Pressure.Linear g d C) := by
  obtain ⟨A, hA, ha⟩ := linear hij hb hB 1
  refine ⟨A, hA, fun β hβ => ?_⟩
  have hp := hb.le.trans hβ.1
  have hs (d : ℝ) : ∃ C : ℝ, Pressure.Linear (Pressure.gain β hij 0) d C := by
    obtain ⟨C, _, hc⟩ := linear hij hb hB d
    exact ⟨C, hc β hβ⟩
  exact ⟨pressure_pair hp hij hs, gain_shape hp hβ.2 hij 0, ha β hβ, hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape

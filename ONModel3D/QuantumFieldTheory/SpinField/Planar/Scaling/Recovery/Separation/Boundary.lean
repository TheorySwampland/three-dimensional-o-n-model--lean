module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Event
import Mathlib.Tactic.Positivity

/-! # The magnetic boundary of a rectangle

The two-sided germ and the germs seen only from the interior or only
from the exterior each give the same completed common record. Each
germ separates the two regional observations. All three statements
hold at every nonzero magnetic weak limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info info_le info_mono)
open Block.Placement (inside outside)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {u v : Point 2} (hw : ∀ j, u j < v j)

include hν hS ha h hμ hw

/-- The three observations in the boundary Markov property, using the
open metric neighbourhoods of the actual topological boundary. -/
theorem rectangle :
    let D := inside u v
    let E := (closure D)ᶜ
    let K := frontier D
    Markov μ.toMeasure (info D) (info E) (germ K) ∧
      Markov μ.toMeasure (info D) (info E) (sideGerm K D) ∧
      Markov μ.toMeasure (info D) (info E) (sideGerm K E) := by
  let r : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hp (n) : 0 < r n := by unfold r; positivity
  have hr : Antitone r := fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Antitone (fun _ : ℕ => (0 : ℝ)) := fun _ _ _ => le_rfl
  have hband (n) := band_eq_thickening hw (hp n)
  have hi (n) := band_inside (u := u) (v := v) (hp n).le
  have ho (n) := band_outside (u := u) (v := v) (hp n).le
  dsimp only
  rw [compl_closure_inside hw,germ_eq _ hp ht,sideGerm_eq _ _ hp ht,sideGerm_eq _ _ hp ht]
  refine ⟨?_,?_,?_⟩
  · simp_rw [← hband]
    exact shrinking hν hS ha h hμ hw hr hr ht ht fun n => add_pos (hp n) (hp n)
  · simp_rw [← hband,← hi]
    exact shrinking hν hS ha h hμ hw hr hz ht tendsto_const_nhds fun n => by
      simpa only [add_zero] using hp n
  simp_rw [← hband,← ho]
  exact shrinking hν hS ha h hμ hw hz hr tendsto_const_nhds ht fun n => by
    simpa only [zero_add] using hp n

/-- An equality of completed sigma algebras, including both one-sided
forms of the boundary record. -/
theorem intersection :
    let D := inside u v
    let E := (closure D)ᶜ
    let K := frontier D
    let M := fun J => eventuallyMeasurableSpace J (ae μ.toMeasure)
    M (germ K) = M (info D) ⊓ M (info E) ∧
      M (sideGerm K D) = M (germ K) ∧ M (sideGerm K E) = M (germ K) := by
  obtain ⟨h₀,h₁,h₂⟩ := rectangle hν hS ha h hμ hw
  have he := h₀.intersection (info_le _)
  exact ⟨he,(h₁.intersection (info_le _)).trans he.symm,(h₂.intersection (info_le _)).trans he.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

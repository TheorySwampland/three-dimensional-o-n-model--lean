module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Energy
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Passing the trace test on the infrared end of the heated orbit.
After the angular comparison the deficit vanishes on the entire end,
so a constant potential suffices there. An invariant measure and the
one-dimensional trace spectrum criterion can then be used on this end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (cluster)
open Critical.Interaction (Scales)
open Equator (equality fixed)
open Equator.Law (Axis Evolution)

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η r : ℝ} {δ D A : FieldLaw 2 → ℝ}

theorem Orbit.endpoint_equality (h : Orbit P G η) (ha : Angular P G δ) (hQ : Q ∈ cluster P G) :
    Q ∈ equality (cluster P G) action δ := by
  obtain ⟨s, hs, hl⟩ := h.realize hQ
  exact ⟨hQ, h.flat ha (tendsto_abs_atTop_atTop.comp hs) hl⟩

/-- The endpoint flow carries zero potential change on every time
interval. This conclusion uses the integral along the original orbit,
without taking a limit of a potential at infinity. -/
theorem Orbit.evolution (h : Orbit P G η) (ha : Angular P G δ) :
    Evolution (cluster P G) action (fun _ => 0) δ := by
  have he (Y) (hY : Y ∈ cluster P G) := (h.endpoint_equality ha hY).2
  refine ⟨⟨fun _ hY => h.invariant hY, ?_, ?_, ?_, ?_⟩,
    fun _ hY => h.action_zero hY, fun _ hY => h.action_add hY,
    h.continuousOn_action, upperSemicontinuousOn_const⟩
  · intro Y hY
    have h₀ := he Y hY 0
    rw [h.action_zero hY] at h₀
    exact h₀.ge
  · intro Y hY t ht
    exact ((he Y hY t).le.not_gt ht).elim
  · intro Y hY a b
    simp only [he Y hY]
    exact intervalIntegrable_const
  · intro Y hY t
    simp [he Y hY]

/-- It suffices to know rigidity for equality of one monotone axis
window, and the single-window spectral comparison along each zero
deficit orbit. All bounds on the scale-dependent Laplace reading
then follow by compactness. -/
theorem Orbit.trace (h : Orbit P G η) (ha : Angular P G δ)
    (hr : 0 < r) (hc : ContinuousOn D (cluster P G))
    (hm : ∀ Y ∈ equality (cluster P G) action δ, D Y ≤ D (action r Y))
    (he : ∀ Y ∈ equality (cluster P G) action δ, D (action r Y) = D Y →
      ∃ Δ : ℝ, Scales Y Δ)
    (hA : ContinuousOn A (cluster P G))
    (hz : ∀ Y ∈ cluster P G, A Y = 0 ↔ ∃ Δ : ℝ, Scales Y Δ)
    (hs : ∀ Y ∈ equality (cluster P G) action δ,
      Nonempty (Equator.Law.Trace.AxisSpectrum (fun t => A (action t Y)))) :
    Trace P G := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have := h.metrizable
  have hi := h.evolution ha
  have hf (Y) (hY : Y ∈ cluster P G) :
      (∃ Δ : ℝ, Scales Y Δ) ↔ Y ∈ fixed (cluster P G) action :=
    ⟨fun ⟨_, hΔ⟩ => ⟨hY, h.action_fixed hY hΔ⟩,
      fun hfix => he Y (h.endpoint_equality ha hY) (congrArg D (hfix.2 r))⟩
  have a : Axis (cluster P G) action δ D r :=
    ⟨hr, hc, hm, fun Y hY hy => ((hf Y hY.1).mp (he Y hY hy)).2⟩
  obtain ⟨B, hB⟩ := h.isCompact.bddAbove_image hA
  have heq : equality (cluster P G) action δ = fixed (cluster P G) action := by
    refine hi.equality_eq_fixed h.isCompact a hA (fun Y hY => (hz Y hY).trans (hf Y hY)) ?_
    intro Y hY
    obtain ⟨v⟩ := hs Y hY
    exact ⟨v.profile (B := B) fun t => hB ⟨_, h.invariant hY.1 t, rfl⟩⟩
  refine ⟨δ, ha, fun Y hY hflat => (hf Y hY).mpr ?_⟩
  rw [← heq]
  exact ⟨hY, hflat⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

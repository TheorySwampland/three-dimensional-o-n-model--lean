module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Step
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choosing the parameter and public plan together. The true
plan is paid for before being removed, so the selected panel can be
used at the next level without carrying any extra exact readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site} {r : ℕ} {J : Finset Site}
    {L R : Panel} {M D C : ℝ}

theorem Table.chain (T : Table ν) (P : Finset Site) {U : Finset Site} (hd : Disjoint U J) :
    Layer.cmi ν J P U ≤ Layer.cmi ν ∅ (J ∪ P) U := by
  rw [← T.exact_cost, ← T.exact_cost, cmi_symm, cmi_symm _ (truth (J ∪ P))]
  simp only [truth_union, show truth ∅ = ∅ by simp [truth], cmi_chain, empty_union]
  exact le_add_of_nonneg_left (T.ssa.cmi_nonneg_of_disjoint (truth_disjoint hd))

/-- The probability space can carry the real parameter and the
independent finite choice of true boxes. D is the small positive
power of the ratio, M the cap on the new panel's precision. -/
structure Trial (g : Gap c r J) (T : Table ν) (L R : Panel) (M D C : ℝ)
    (Ω : Type) [MeasurableSpace Ω] where
  μ : ProbabilityMeasure Ω
  U : Finset Site
  Y : Ω → Panel
  A : Ω → Finset Site
  inner : U ⊆ g.middle
  free : Disjoint U J
  support : ∀ t, (Y t).Fits U M
  plan : ∀ t, A t ⊆ U
  budget : Layer.cmi ν ∅ (J ∪ g.P) U ≤ C * D
  first : Integrable (fun t => g.gain T (Y t) (A t)) μ.toMeasure
  second : Integrable (fun t => g.cross T L R (Y t) (A t)) μ.toMeasure
  design : (∫ t, g.gain T (Y t) (A t) ∂μ.toMeasure) ≤
    C / D ^ 2 * (1 + Layer.cmi ν J g.P U)
  bridge : (∫ t, g.cross T L R (Y t) (A t) ∂μ.toMeasure) ≤ C / D

private theorem budget_le {b : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D) (hb : b ≤ C * D) :
    C / D ^ 2 * (1 + b) + C / D ≤ 3 * C ^ 2 / D := by
  have hp : 0 < D := by linarith
  have hq : 0 < C := by linarith
  have he : 1 + b ≤ 2 * (C * D) := by nlinarith [one_le_mul_of_one_le_of_one_le hc hd]
  calc
    _ ≤ C / D ^ 2 * (2 * (C * D)) + C ^ 2 / D :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (div_le_div_of_nonneg_right (by nlinarith) hp.le)
    _ = 3 * C ^ 2 / D := by field_simp; ring

theorem Trial.select {g : Gap c r J} {T : Table ν} {Ω : Type} [MeasurableSpace Ω]
    (t : Trial g T L R M D C Ω) (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band) :
    ∃ Y : Panel, Y.Fits g.band M ∧ g.fee T Y ≤ C * D ∧
      g.error T Y ≤ g.left.error T L + g.right.error T R + 3 * C ^ 2 / D := by
  have hb := (T.chain g.P t.free).trans t.budget
  obtain ⟨x, hx⟩ := exists_le_integral (t.first.add t.second)
  simp only [Pi.add_apply] at hx
  rw [integral_add t.first t.second] at hx
  have hi := (t.support x).1.trans t.inner
  refine ⟨t.Y x, ⟨hi.trans g.middle_band, (t.support x).2⟩,
    (g.fee_le T t.inner (t.support x).1).trans hb, ?_⟩
  apply (g.splice T hl hr hi ((t.plan x).trans t.inner)).trans
  exact add_le_add le_rfl (hx.trans ((add_le_add t.design t.bridge).trans (budget_le hc hd hb)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end

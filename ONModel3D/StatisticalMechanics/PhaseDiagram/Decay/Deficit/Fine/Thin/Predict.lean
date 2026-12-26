module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Plane

/-! A single observable on the midway plane controls all the translated readings seen by the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Stiffness.Markov CenterPlane

def Basic (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R w q : ℕ)
    (B : ℝ) : Prop :=
  ∀ (p : ℤ) (x : Site), p + (w:ℤ)/4 ≤ x 0 → x 0 ≤ p + 2*w →
    ∀ Z, Dual ν.toMeasure q Z → Measurable[past N p] Z →
      |∫ σ, Z σ * field i j ν R x σ ∂ν.toMeasure| ≤ B

theorem Basic.forecast (hb : Basic i j ν R w q B) (hq : 2 ≤ q)
    (h₁ : a+(w:ℤ)/4 ≤ x 0) (h₂ : x 0 ≤ a+2*w)
    (he : condExp (past N a) ν.toMeasure (field i j ν R x) =ᵐ[ν.toMeasure] F) :
    ∫ σ, |F σ|^q ∂ν.toMeasure ≤ B^q := by
  obtain ⟨Z,⟨hz,hm⟩,hl⟩ := Past.select hq (field_tame i j ν R x) he
  rw [← root_pow ν.toMeasure (by omega : 1 ≤ q)]
  exact pow_le_pow_left₀ (root_nonneg _ _ _) (hl.trans_le
    ((le_abs_self _).trans (hb a x h₁ h₂ Z hz hm))) _

theorem slide (hr : IsReflectionPositiveState ν.toMeasure)
    (he : condExp (past N a) ν.toMeasure (field i j ν R x) =ᵐ[ν.toMeasure] F)
    (hz : Tame Z) (hm : Measurable[past N p] Z) (ha : p ≤ a+z 0) :
    (∫ σ, Z σ * field i j ν R (x+z) σ ∂ν.toMeasure) =
      ∫ σ, Z σ * F (Model.move z σ) ∂ν.toMeasure := by
  have hy := field_tame i j ν R (x+z)
  have hv := observed_mono (N := N) (show lower 0 p ⊆ lower 0 (a+z 0) from
    fun _ h => (show _ ≤ p from h).trans ha)
  simp only [mul_comm (Z _)]
  rw [integral_mul_condExp hy.integrable (hm.mono hv le_rfl).stronglyMeasurable
    (hy.mul hz).integrable]
  exact integral_congr_ae (by
    filter_upwards [translate hr z he] with σ hσ
    exact congrArg (· * Z σ) hσ)

theorem move_tame (hr : IsReflectionPositiveState ν.toMeasure) (h : Tame F) (z : Site) :
    Tame fun σ => F (Model.move z σ) := by
  obtain ⟨hf,C,hC⟩ := h
  exact ⟨hf.comp (Ratio.Trace.Shift.stationary hr z).measurable, C, fun _ => hC _⟩

theorem move_moment (hr : IsReflectionPositiveState ν.toMeasure) (h : Tame F) (z : Site) (q : ℕ) :
    (∫ σ, |F (Model.move z σ)|^q ∂ν.toMeasure) = ∫ σ, |F σ|^q ∂ν.toMeasure := by
  have ht : MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure := Ratio.Trace.Shift.stationary hr _
  rw [← integral_map (f := fun σ => |F σ|^q) ht.aemeasurable,ht.map_eq]
  exact (h.abs.pow q).1.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end

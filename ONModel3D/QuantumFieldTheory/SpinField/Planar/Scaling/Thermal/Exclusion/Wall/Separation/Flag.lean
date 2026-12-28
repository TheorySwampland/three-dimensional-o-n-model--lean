module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Report

/-! A small shared denominator costs only its threshold, and
a large remote numerator is rare in the vacuum. These estimates
are uniform even if the normalizing scalar grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {L B K : Set Site} {U X : Reading} {a c t : ℝ} {μ : Measure Spin}

def below (a c : ℝ) (X : Reading) : Reading := {σ | c * X σ < a}.indicator 1

def above (a c : ℝ) (X : Reading) : Reading := {σ | a < c * X σ}.indicator 1

theorem below_valid (a c : ℝ) (hx : Valid X) : Valid (below a c X) :=
  (show Valid (1:Reading) from ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask
    (measurableSet_lt (measurable_const.mul hx.1) measurable_const)

theorem above_valid (a c : ℝ) (hx : Valid X) : Valid (above a c X) :=
  (show Valid (1:Reading) from ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask
    (measurableSet_lt measurable_const (measurable_const.mul hx.1))

theorem below_on (a c : ℝ) (hd : DependsOn X B) : DependsOn (below a c X) B := by
  intro σ τ he
  simp [below,Set.indicator,hd he]

theorem above_on (a c : ℝ) (hd : DependsOn X B) : DependsOn (above a c X) B := by
  intro σ τ he
  simp [above,Set.indicator,hd he]

theorem below_cost (hu : Valid U) (hk : L ∩ B = K) (c : ℝ) (ha : 0 < a) :
    c * (∫ σ, predictOld B U σ * below a c (supply L B K U) σ ∂vacuum) ≤ a := by
  let Y := supply L B K U
  have hy := supply_valid L B K hu
  have hl := below_valid a c hy
  rw [← supply_pair hk hu hl (below_on a c (supply_on hk U)),← integral_const_mul]
  have ht := integral_mono (((hy.mul hl).int vacuum).const_mul c)
    (integrable_const a) fun σ => by
      change c * (Y σ * below a c Y σ) ≤ a
      by_cases hs : c * Y σ < a
      · simp [below,Set.indicator,hs,hs.le]
      simp [below,Set.indicator,hs,ha.le]
  rwa [integral_const,probReal_univ,one_smul] at ht

theorem above_rare [IsProbabilityMeasure μ] (h : Subdensity μ c U) (B : Set Site)
    (t : ℝ) :
    t * (∫ σ, above t c (predictOld B U) σ ∂vacuum) ≤ 1 := by
  let X := predictOld B U
  have hx := predictOld_valid B h.2.1
  have hu := h.marginal (B := B) (Y := 1)
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ (fun _ _ _ => rfl)
  simp only [Pi.one_apply,mul_one,integral_const,probReal_univ,one_smul] at hu
  refine le_trans ?_ hu
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (((above_valid t c hx).int vacuum).const_mul t)
    ((hx.int vacuum).const_mul c) fun σ => ?_
  change t * above t c X σ ≤ c * X σ
  by_cases hs : t < c * X σ
  · simp [above,Set.indicator,hs,hs.le]
  simpa [above,Set.indicator,hs] using mul_nonneg h.1.le (hx.2 σ).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

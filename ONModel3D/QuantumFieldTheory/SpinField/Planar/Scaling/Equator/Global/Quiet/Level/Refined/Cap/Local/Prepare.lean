module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

/-! Complete a local contraction to the vacuum state on its
commuting side. The finite-factor exterior form is positive
and bounds its own mutual information term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible admissible_zero reading_mono reading_nonneg)
open Read.Mix (value value_unit)
open Refined.Form (exterior)
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q F : VonNeumannAlgebra H} {Ω x : H} {Y : H →L[ℂ] H}

theorem complete (hY : Y ∈ Q.commutant) (h : ‖Y‖ ≤ 1) (Ω : H) :
    ∃ U ∈ Q.commutant, Together Q (Y Ω) (U Ω) Ω 0 := by
  let D := 1 - star Y * Y
  have hp : 0 ≤ D := by
    apply sub_nonneg.mpr
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg Y)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith only [h,norm_nonneg Y]
  let U := CFC.sqrt D
  have hu : star U * U = D := by
    rw [show U = CFC.sqrt D from rfl,(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ hp
  have hm : U ∈ Q.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => ?_
    have hc : Commute a D := VonNeumannAlgebra.mem_commutant_iff.mp
      (show D ∈ Q.commutant from sub_mem (one_mem _) (mul_mem (star_mem hY) hY)) _ ha
    exact (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  refine ⟨U,hm,fun a ha => ?_⟩
  rw [Blend.acted hY ha,Blend.acted hm ha,hu]
  have hz : expect (0:H) a = 0 := by simp [expect_apply]
  rw [hz,add_zero]
  unfold D
  rw [sub_mul,one_mul,map_sub,add_sub_cancel]

theorem lower (hΩ : ‖Ω‖ = 1) (hx : Admissible Q x Ω) (F : VonNeumannAlgebra H) :
    0 ≤ Read.Mix.value F Q.commutant x ∧ Read.Mix.value F Q.commutant x ≤ exterior F Q x Ω := by
  constructor
  · by_cases h : x = 0
    · rw [h,Read.Mix.value_zero]
    exact mul_nonneg (sq_nonneg _) (mutual_nonneg (Read.Mix.norm_direction h) _ _)
  unfold exterior
  linarith only [reading_nonneg F x hΩ,reading_mono hx hΩ (truncateRail_le Q F)]

theorem finite_bound [TopologicalSpace.SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (hf : Factor F) (hl : F ≤ Q) (ht : Approximable (truncateRail Q F))
    (hY : Y ∈ Q.commutant) (h : ‖Y‖ ≤ 1) :
    Read.Mix.value F Q.commutant (Y Ω) ≤ mutualInfo Ω F Q.commutant := by
  obtain ⟨U,hU,he⟩ := complete hY h Ω
  have hx := Corner.Approx.prepared hΩ hY
  have hu := Corner.Approx.prepared hΩ hU
  have hv : Admissible Q Ω Ω := by
    simpa using Corner.Approx.prepared hΩ (one_mem Q.commutant)
  have ha := Form.exterior_factor hf hl ht he hΩ hx hu hv (admissible_zero _ _)
  have h₁ := lower hΩ hx F
  have h₂ := lower hΩ hu F
  simp [exterior,Read.Mix.value_zero,Corner.Mix.reading_zero,value_unit hΩ,
    Blend.vacuum_reading _ hΩ] at ha
  unfold exterior at h₁ h₂
  linarith only [ha,h₁.2,h₂.1,h₂.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Redraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The absolute error of the sampling ratio is measured by a sign
test of the current cell. Its two means are bounded by a comparison of
the corresponding full conditional laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open LayerBridge.Exterior (read continuous_read)
open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {T : Finset Site} {i : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem step_deviation (h : Reported ν p P κ δ) (hi : i ∈ T) (hT : T ⊆ box R)
    (q : Word A R × Ω) {Z : Word A R × Ω → ℝ} {B : ℝ} (hZ : Test Z B)
    (he : ∀ᵐ q' ∂completion μ L t T i q, key L t T i q = key L t T i q')
    (hc : ∀ q' : Word A R × Ω, key L t T i q = key L t T i q' →
      ∀ f : Ω → ℝ, Test f 1 → DependsOn f (tile 0 L i : Set Site) →
        |(∫ ξ, f ξ ∂(resample P q.1 T q.2).toMeasure) -
          ∫ ξ, f ξ ∂(resample P q'.1 T q'.2).toMeasure| ≤ Z q + Z q') :
    (∫ τ, |stepRatio P μ t T i q.1 q.1 τ - 1| ∂(resample P q.1 T q.2).toMeasure) ≤
      Z q + ∫ q', Z q' ∂completion μ L t T i q := by
  let V := tile 0 L i
  let ρ := (resample P q.1 T q.2).toMeasure
  let K := completion μ L t T i q
  let r := stepRatio P μ t T i q.1 q.1
  let g (τ : Ω) := r (fillRegion V q.2 (read V τ))
  let f (τ : Ω) : ℝ := if 1 ≤ g τ then 1 else -1
  obtain ⟨D,hD⟩ := stepRatio_bounds h μ t T i
  have hr : Test r D := (hD _ _).1
  have hg : Measurable g := hr.1.comp ((continuous_fill V q.2).measurable.comp (continuous_read V).measurable)
  have hf : Test f 1 := by
    refine ⟨Measurable.ite (measurableSet_le measurable_const hg) measurable_const measurable_const,
      fun τ => ?_⟩
    unfold f
    split <;> norm_num
  have hl : DependsOn f (V : Set Site) := by
    intro τ ξ hx
    have h₁ : read V τ = read V ξ := funext fun j => hx j.val j.property
    simp only [f,g,h₁]
  have heq : (∫ τ, |r τ - 1| ∂ρ) = (∫ τ, r τ * f τ ∂ρ) - ∫ τ, f τ ∂ρ := by
    rw [← integral_sub ((hr.mul hf).integrable ρ) (hf.integrable ρ)]
    refine integral_congr_ae ?_
    filter_upwards [resample_fixed (P := P) (y := q.1) (V := T) (σ := q.2)] with τ ht
    have h₁ : g τ = r τ := by
      refine stepRatio_congr P μ t q.1 q.1 (fun w hw => ?_)
      by_cases hw' : w ∈ V
      · simp only [fillRegion,dite_eq_left hw',LayerBridge.Exterior.read]
      · rw [fillRegion,dite_eq_right hw']
        exact (ht w fun hmem => hw (mem_erase.mpr ⟨fun hwi => hw' (Block.mem_tile.mpr hwi),hmem⟩)).symm
    dsimp only [f]
    rw [h₁]
    split_ifs with hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp hh))]
      ring
  let F (q' : Word A R × Ω) := ∫ ξ, f ξ ∂(resample P q'.1 T q'.2).toMeasure
  have hF : Test F 1 := ⟨measurable_from_prod_countable_right fun _ => (resample_test hf).1,
    fun _ => hf.mean _⟩
  have h₁ : (∫ τ, r τ * f τ ∂ρ) = ∫ q', F q' ∂K := redraw_test h μ t hi hT _ _ hf hl
  have h₂ : (∫ q', F q' ∂K) - F q ≤ Z q + ∫ q', Z q' ∂K := by
    have h₃ := integral_mono_ae ((hF.integrable K).sub (integrable_const (F q)))
      ((integrable_const (Z q)).add (hZ.integrable K))
      (he.mono fun q' hh => (le_abs_self (F q' - F q)).trans ((abs_sub_comm _ _).trans_le (hc q' hh f hf hl)))
    rwa [integral_sub' (hF.integrable K) (integrable_const _),integral_add' (integrable_const _)
      (hZ.integrable K),integral_const,integral_const,probReal_univ,one_smul,one_smul] at h₃
  exact heq.trans_le (by rw [h₁]; exact h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Zero
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass the bounded moments of the smoothed spin cell to the initial
rung under the local density of the true trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Real (exp)
open Finset Function
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Reflect.Trial (rungAt rungAt_eq)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L N n t k m R : ℕ} {P : Sensor A 0 L}
    {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {C H d κ δ X : ℝ} {v b : Site} {j : Fin 3}

def term (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (v : Site) (r : ℕ)
    (q : Word A N × Ω) := rungAt ν P r v q.1 q.2

theorem term_test (h : Reported ν p P κ δ) (v : Site) (r : ℕ) :
    ∃ B, Stress.Fixed.Gap.Report.Test (term (N := N) ν P v r) B := by
  obtain ⟨B,hB⟩ := Reflect.Trial.rungAt_test (R := N) h r
  exact ⟨B,measurable_from_prod_countable_right fun x => (hB v x).1,fun q => (hB v q.1).2 q.2⟩

theorem term_mem (h : Reported ν p P κ δ) (v : Site) (r k : ℕ) :
    MemLp (term ν P v r) k μ := by
  obtain ⟨B,hm,hB⟩ := term_test (N := N) h v r
  exact MemLp.of_bound hm.aestronglyMeasurable B (.of_forall fun q => by
    rw [Real.norm_eq_abs]; exact hB q)

theorem start (hν : IsFreeBoundaryState betaChi ν) (B : ℕ → ℝ) (κ C : ℝ) (hk : 1 ≤ k) :
    ∃ M ≥ (1:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {L N m : ℕ} {P : Sensor A 0 L} {p : Reference.Letters A} {δ : ℝ}
      {μ : Measure (Word A N × Ω)} [IsProbabilityMeasure μ],
      Reported ν p P κ δ → 1 ≤ L →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      Density ν μ L (m+7) (exp C) → ∀ v ∈ box m, lpNorm (term ν P v 1) k μ ≤ M := by
  obtain ⟨D,hD⟩ := zero_tame hν B
  let M := exp C * Real.sqrt (D (k*2)^(k*2))
  let H := (1+64*|Real.log κ|)^k * (2^k * (1+|M|))
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro A _ _ _ _ L N m P p δ μ _ h hl hb hd v hv
  let f := zero ν L v
  have ht := hD L hl hb v
  have hf : IsBoundedObservable f := ⟨ht.measurable,ht.bounded⟩
  have he : (∫ q, |f q.2|^k ∂μ) ≤ M := by
    refine (hd _ (raise hf k) (fun _ _ h => ?_)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le)
    · unfold f
      rw [zero_local ν L hv h]
    simp_rw [← pow_mul]
    exact ht.moment (by omega)
  obtain ⟨M',hM'⟩ := ht.bounded
  have hm := (term_test (N := N) h v 1).choose_spec.1
  obtain ⟨hu,hu'⟩ := power_shift (μ := μ) hm (ht.measurable.comp measurable_snd)
    (fun q => hM' q.2) (by positivity : 0 ≤ 64*|Real.log κ|) (zero_error h v) he
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show k ≠ 0 by omega)).mp ?_
  rw [lpNorm_power hm.aestronglyMeasurable hk]
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)
    hu (.of_forall fun q => pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _)).trans ?_
  exact hu'.trans ((le_max_right _ H).trans (le_self_pow₀ (le_max_left _ _) (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end

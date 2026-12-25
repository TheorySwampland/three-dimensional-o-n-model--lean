module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! An abstract law of binary reports together with a configuration. The posterior
density after `k` reports is multiplied by one plus the sign times the signal; a second,
larger density pays for the paths which are given up. Kept laws of protocols and their
refinements have this form, positive/change.md (1) and positive/companion.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A law of `K` binary reports. The conditional probability of the report `y` given the
configuration and the past is `(1 + y * signal) / 2` under the density, and
`(1 + y * raw) / 2` is the factor of the larger density `shadow`, which may lose mass. -/
structure Walk (μ : Measure Ω) (K : ℕ) where
  density : ℕ → Record K → Ω → ℝ
  shadow : ℕ → Record K → Ω → ℝ
  signal : Fin K → Record K → Ω → ℝ
  raw : Fin K → Record K → Ω → ℝ
  density_nonneg : ∀ k ξ ω, 0 ≤ density k ξ ω
  density_le : ∀ k ξ ω, density k ξ ω ≤ shadow k ξ ω
  density_known : ∀ k ω, Known k fun ξ => density k ξ ω
  shadow_known : ∀ k ω, Known k fun ξ => shadow k ξ ω
  signal_known : ∀ (k : Fin K) ω, Known k.val fun ξ => signal k ξ ω
  raw_known : ∀ (k : Fin K) ω, Known k.val fun ξ => raw k ξ ω
  signal_le : ∀ k ξ ω, |signal k ξ ω| ≤ 1
  raw_le : ∀ k ξ ω, |raw k ξ ω| ≤ 1
  density_integrable : ∀ k ξ, Integrable (density k ξ) μ
  shadow_integrable : ∀ k ξ, Integrable (shadow k ξ) μ
  signal_measurable : ∀ k ξ, AEStronglyMeasurable (signal k ξ) μ
  raw_measurable : ∀ k ξ, AEStronglyMeasurable (raw k ξ) μ
  density_succ : ∀ (k : Fin K) ξ ω, density (k.val+1) ξ ω =
    density k.val ξ ω * (1 + sign (ξ k) * signal k ξ ω)
  shadow_succ : ∀ (k : Fin K) ξ ω, shadow (k.val+1) ξ ω ≤
    shadow k.val ξ ω * (1 + sign (ξ k) * raw k ξ ω)

namespace Walk

variable {μ : Measure Ω} {K : ℕ} (T : Walk μ K) {k : ℕ} {ξ : Record K} {F G : Ω → ℝ}

/-- The mass of the density after `k` reports. -/
def mass (k : ℕ) (ξ : Record K) : ℝ := ∫ ω, T.density k ξ ω ∂μ

/-- The posterior mean of a function of the configuration. -/
def mean (k : ℕ) (ξ : Record K) (F : Ω → ℝ) : ℝ := (∫ ω, T.density k ξ ω * F ω ∂μ) / T.mass k ξ

/-- The mean with the larger density, normalized by the mass of the smaller one. -/
def wide (k : ℕ) (ξ : Record K) (F : Ω → ℝ) : ℝ := (∫ ω, T.shadow k ξ ω * F ω ∂μ) / T.mass k ξ

/-- The part of the larger density which is given up in the step `k`. -/
def lost (k : Fin K) (ξ : Record K) (F : Ω → ℝ) : ℝ :=
  (∫ ω, (T.shadow k.val ξ ω * (1 + sign (ξ k) * T.raw k ξ ω) - T.shadow (k.val+1) ξ ω) * F ω ∂μ) /
    T.mass (k.val+1) ξ

/-- A bounded measurable function of the configuration. -/
def Tame (μ : Measure Ω) (F : Ω → ℝ) : Prop := AEStronglyMeasurable F μ ∧ ∃ B, ∀ ω, |F ω| ≤ B

theorem Tame.const (c : ℝ) : Tame μ fun _ => c := ⟨aestronglyMeasurable_const, |c|, fun _ => le_rfl⟩

theorem Tame.mul (hF : Tame μ F) (hG : Tame μ G) : Tame μ fun ω => F ω * G ω := by
  obtain ⟨hF,A,hA⟩ := hF
  obtain ⟨hG,B,hB⟩ := hG
  refine ⟨hF.mul hG, A*B, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) ((abs_nonneg _).trans (hA ω))

theorem Tame.add (hF : Tame μ F) (hG : Tame μ G) : Tame μ fun ω => F ω + G ω := by
  obtain ⟨hF,A,hA⟩ := hF
  obtain ⟨hG,B,hB⟩ := hG
  exact ⟨hF.add hG, A+B, fun ω => (abs_add_le _ _).trans (add_le_add (hA ω) (hB ω))⟩

theorem Tame.prod {ι : Type} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i, Tame μ (f i)) :
    Tame μ fun ω => ∏ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (μ := μ) 1
  | insert i s hi ih => simpa only [prod_insert hi] using (h i).mul ih

theorem tame_signal (k : Fin K) (ξ : Record K) : Tame μ (T.signal k ξ) :=
  ⟨T.signal_measurable k ξ, 1, T.signal_le k ξ⟩

theorem tame_raw (k : Fin K) (ξ : Record K) : Tame μ (T.raw k ξ) :=
  ⟨T.raw_measurable k ξ, 1, T.raw_le k ξ⟩

theorem Tame.integrable {w : Ω → ℝ} (hw : Integrable w μ) (hF : Tame μ F) :
    Integrable (fun ω => w ω * F ω) μ := by
  obtain ⟨hF,A,hA⟩ := hF
  exact hw.mul_bdd hF (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hA ω)

theorem shadow_nonneg (k : ℕ) (ξ : Record K) (ω : Ω) : 0 ≤ T.shadow k ξ ω :=
  (T.density_nonneg k ξ ω).trans (T.density_le k ξ ω)

theorem mass_nonneg (k : ℕ) (ξ : Record K) : 0 ≤ T.mass k ξ :=
  integral_nonneg (T.density_nonneg k ξ)

/-- The mean of the signal, the mean of the next report. -/
def drift (k : Fin K) (ξ : Record K) : ℝ := T.mean k.val ξ (T.signal k ξ)

theorem mean_mul_mass (h : T.mass k ξ ≠ 0) (F : Ω → ℝ) :
    T.mean k ξ F * T.mass k ξ = ∫ ω, T.density k ξ ω * F ω ∂μ := div_mul_cancel₀ _ h

/-- The mass after the next report. -/
theorem mass_succ (k : Fin K) (h : T.mass k.val ξ ≠ 0) :
    T.mass (k.val+1) ξ = T.mass k.val ξ * (1 + sign (ξ k) * T.drift k ξ) := by
  have h1 := T.mean_mul_mass h (T.signal k ξ)
  rw [mul_add, mul_one, mul_left_comm, mul_comm (T.mass _ _) (T.drift k ξ), drift, h1, mass, mass,
    ← integral_const_mul, ← integral_add (T.density_integrable _ _)
      (((T.tame_signal k ξ).integrable (T.density_integrable _ _)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [T.density_succ]
  ring

/-- The posterior mean after the next report. -/
theorem mean_succ (k : Fin K) (h : T.mass k.val ξ ≠ 0) (h' : T.mass (k.val+1) ξ ≠ 0)
    (hF : Tame μ F) : T.mean (k.val+1) ξ F = (1 + sign (ξ k) * T.drift k ξ)⁻¹ *
      (T.mean k.val ξ F + sign (ξ k) * T.mean k.val ξ fun ω => T.signal k ξ ω * F ω) := by
  have h1 := T.mass_succ k h
  have h2 : 1 + sign (ξ k) * T.drift k ξ ≠ 0 := fun h3 => h' (by rw [h1, h3, mul_zero])
  have h3 : ∫ ω, T.density (k.val+1) ξ ω * F ω ∂μ = ∫ ω, T.density k.val ξ ω * F ω ∂μ +
      sign (ξ k) * ∫ ω, T.density k.val ξ ω * (T.signal k ξ ω * F ω) ∂μ := by
    rw [← integral_const_mul, ← integral_add (hF.integrable (T.density_integrable _ _))
      ((((T.tame_signal k ξ).mul hF).integrable (T.density_integrable _ _)).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [T.density_succ]
    ring
  rw [mean, h3, h1, mean, mean]
  field_simp

/-- The wide mean after the next report, up to the positive part which is given up. -/
theorem wide_succ (k : Fin K) (h : T.mass k.val ξ ≠ 0) (h' : T.mass (k.val+1) ξ ≠ 0)
    (hF : Tame μ F) : T.wide (k.val+1) ξ F = (1 + sign (ξ k) * T.drift k ξ)⁻¹ *
      (T.wide k.val ξ F + sign (ξ k) * T.wide k.val ξ fun ω => T.raw k ξ ω * F ω) -
        T.lost k ξ F := by
  have h1 := T.mass_succ k h
  have h2 : 1 + sign (ξ k) * T.drift k ξ ≠ 0 := fun h3 => h' (by rw [h1, h3, mul_zero])
  have hi := hF.integrable (T.shadow_integrable k.val ξ)
  have hi' := (((T.tame_raw k ξ).mul hF).integrable (T.shadow_integrable k.val ξ)).const_mul
    (sign (ξ k))
  have h3 : (∫ ω, (T.shadow k.val ξ ω * (1 + sign (ξ k) * T.raw k ξ ω) -
      T.shadow (k.val+1) ξ ω) * F ω ∂μ) = ∫ ω, T.shadow k.val ξ ω * F ω ∂μ +
        sign (ξ k) * ∫ ω, T.shadow k.val ξ ω * (T.raw k ξ ω * F ω) ∂μ -
          ∫ ω, T.shadow (k.val+1) ξ ω * F ω ∂μ := by
    have hj : Integrable (fun ω => T.shadow k.val ξ ω * F ω +
        sign (ξ k) * (T.shadow k.val ξ ω * (T.raw k ξ ω * F ω))) μ := hi.add hi'
    rw [← integral_const_mul, ← integral_add hi hi',
      ← integral_sub hj (hF.integrable (T.shadow_integrable _ ξ))]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    ring
  rw [lost, h3, wide, wide, wide, h1]
  field_simp
  ring

/-- What is given up is a positive functional. -/
theorem lost_nonneg (k : Fin K) (ξ : Record K) (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ T.lost k ξ F :=
  div_nonneg (integral_nonneg fun ω => mul_nonneg (sub_nonneg.mpr (T.shadow_succ k ξ ω)) (hF ω))
    (T.mass_nonneg _ _)

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end

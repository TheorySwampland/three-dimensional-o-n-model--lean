module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Design
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exchange a design average with the reading by outer spins, and separate
the centering from the reading. Both are exact on one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Mesh
open scoped Topology

variable {M : ℝ} {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}

/-- The net has many lattice steps and lies in the cube of size ρ. -/
theorem net_size (t : Spacing) (hM : 1 ≤ M) (hρ : 0 < ρ) (hsize : 204 * t.val * M ≤ ρ)
    {y : Config 2 n} (r : NetRow S Q y t) : ∀ᶠ j in atTop, 4 ≤ r.ℓ j ∧
      (r.a j).val * (⌊ρ * (r.a j).val⁻¹⌋₊ : ℕ) ≤ ρ ∧
      Grid.Net.reach (r.ℓ j) M ≤ ⌊ρ * (r.a j).val⁻¹⌋₊ := by
  have ht : 0 < t.val := t.property
  have hd : Tendsto (fun j => (r.a j).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨r.real.fine,.of_forall fun j => (r.a j).property⟩)
  filter_upwards [r.exact,hd.eventually_ge_atTop (4/t.val + 2/ρ)] with j h₆ h₈
  have ha : 0 < (r.a j).val := (r.a j).property
  have hℓ : r.ℓ j = t.val * (r.a j).val⁻¹ := by
    rw [← h₆]
    field_simp
  refine ⟨?_,?_,?_⟩
  · have h₉ : 4/t.val ≤ (r.a j).val⁻¹ := le_trans (by linarith [show 0 < 2/ρ by positivity]) h₈
    rw [hℓ]
    rwa [div_le_iff₀ ht,mul_comm] at h₉
  · refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) ha.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one]
  · refine Nat.le_floor ?_
    have h₉ : 2/ρ ≤ (r.a j).val⁻¹ := le_trans (by linarith [show 0 < 4/t.val by positivity]) h₈
    rw [div_le_iff₀ hρ,mul_comm] at h₉
    have hp : 0 ≤ r.ℓ j := hℓ ▸ by positivity
    have h₁₀ := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 102 * r.ℓ j * M)).le
    have h₁₁ := mul_le_mul_of_nonneg_right hsize (inv_nonneg.mpr ha.le)
    refine h₁₀.trans ?_
    rw [hℓ]
    linarith

/-- The outer points of a row stay apart. -/
theorem Row.apart {y : Config 2 n} (r : Row S Q y) (hρ : 0 < ρ) (hy : Apart (2*ρ) y) :
    ∀ᶠ j in atTop, Apart ρ (position (r.a j) ∘ r.w j) := by
  filter_upwards [Metric.tendsto_nhds.mp r.near ρ hρ] with j hj
  let u := position (r.a j) ∘ r.w j
  have hh (i) : ‖u i - y i‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist _ y i).trans hj.le
  constructor
  · intro i
    have h₁ := norm_sub_norm_le (y i) (u i)
    rw [norm_sub_rev] at h₁
    linarith [hy.1 i,hh i]
  · intro i i' hi
    have he : y i - y i' = (u i - u i') - (u i - y i) + (u i' - y i') := by abel
    have h₁ := (norm_add_le ((u i - u i') - (u i - y i)) (u i' - y i')).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    rw [← he] at h₁
    linarith [hy.2 i i' hi,hh i,hh i']

theorem word_bound (l : Fin n → Fin 2) (w : Fin n → Site) (σ : SpinConfiguration 2) :
    ‖∏ i, (σ (w i)).val (l i)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (PiLp.norm_apply_le (σ (w i)).val (l i)).trans_eq (norm_eq_of_mem_sphere (σ (w i)))

/-- The reading of an average is the average of the readings. -/
theorem entry_average {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (b : Length.Band) (z : Spacing) (l : Fin n → Fin 2) (w : Fin n → Site)
    {G : Ω → SpinConfiguration 2 → ℝ} (hm : Measurable fun x : Ω × SpinConfiguration 2 => G x.1 x.2)
    {A : ℝ} (hi : ∀ ω, Integrable (G ω) (XY.freeState b).toMeasure)
    (hA : ∀ ω, (∫ σ, |G ω σ| ∂(XY.freeState b).toMeasure) ≤ A) :
    AEStronglyMeasurable (fun ω => entry b z (G ω) l w) μ.toMeasure ∧
      entry b z (fun σ => ∫ ω, G ω σ ∂μ.toMeasure) l w =
        ∫ ω, entry b z (G ω) l w ∂μ.toMeasure := by
  let ν := (XY.freeState b).toMeasure
  let P (σ : SpinConfiguration 2) := ∏ i, (σ (w i)).val (l i)
  have hP : Continuous P := word_continuous l w
  have hg : Integrable (fun x : Ω × SpinConfiguration 2 => G x.1 x.2) (μ.toMeasure.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall hi,?_⟩
    refine Integrable.of_bound
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable A
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hA ω
  have hPm : Measurable fun x : Ω × SpinConfiguration 2 => P x.2 :=
    hP.measurable.comp measurable_snd
  have hj : Integrable (fun x : Ω × SpinConfiguration 2 => P x.2 * G x.1 x.2)
      (μ.toMeasure.prod ν) :=
    hg.bdd_mul hPm.aestronglyMeasurable (.of_forall fun x => word_bound l w x.2)
  have he (ω : Ω) : entry b z (G ω) l w = z.val^n * ∫ σ, P σ * G ω σ ∂ν :=
    congrArg (z.val^n * ·) (integral_congr_ae (.of_forall fun σ => mul_comm _ _))
  simp_rw [he]
  refine ⟨((hPm.mul hm).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).const_mul _,
    ?_⟩
  rw [integral_const_mul,integral_integral_swap hj]
  refine congrArg (z.val^n * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  change (∫ ω, G ω σ ∂μ.toMeasure) * P σ = ∫ ω, P σ * G ω σ ∂μ.toMeasure
  rw [integral_const_mul,mul_comm]

theorem entry_centered (b : Length.Band) (z : Spacing) (l : Fin n → Fin 2)
    (w : Fin n → Site) {X : SpinConfiguration 2 → ℝ} (hX : Continuous X) :
    entry b z (Grid.centered (XY.freeState b) X) l w =
      entry b z X l w - entry b z X Fin.elim0 Fin.elim0 * entry b z (fun _ => 1) l w := by
  have h₀ : entry b z X Fin.elim0 (Fin.elim0 : Fin 0 → Site) =
      ∫ σ, X σ ∂(XY.freeState b).toMeasure := by
    simp [entry]
  have h₁ := entry_add b z hX (W := fun _ => -(∫ σ, X σ ∂(XY.freeState b).toMeasure) * 1)
    continuous_const l w
  rw [entry_smul] at h₁
  rw [h₀]
  refine Eq.trans ?_ (h₁.trans (by ring))
  refine congrArg (fun F => entry b z F l w) (funext fun σ => ?_)
  change X σ - _ = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end

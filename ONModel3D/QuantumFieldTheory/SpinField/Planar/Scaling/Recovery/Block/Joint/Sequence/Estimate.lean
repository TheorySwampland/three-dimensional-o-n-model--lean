module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Sequence.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Replace.Separate
import Mathlib.Tactic.Positivity

/-! # Simultaneous replacement in a product of bounded tests

At fixed record length and mesh each factor is replaced by the
conditional average with respect to its own record under the
original marginal. The error is uniform in every local factor
and the remote test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Scaling MeasureTheory Filter
open Cell (information read mean)
open Strong.Mesh (field)
open Distance (sample)
open QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}

variable {I : Type} [Fintype I] {A T : ℕ → I → Set Site} {B : ℕ → Set Site}
    {b : I → ℕ → Cut} {D : I → Set (Point 2)}

theorem sequence (hS : IsRawField S)
    (hA : ∀ᶠ n in atTop, ∀ i j, j ≠ i → A n j ⊆ T n i)
    (hB : ∀ᶠ n in atTop, ∀ i, B n ⊆ T n i)
    (hb : ∀ i, Generates (D i) μ (b i))
    (hu : ∀ i, Contains (D i) a (fun n => A n i))
    (ho : ∀ i, Distance.One (fun n => A n i) (fun n => T n i) ν S z a (b i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ (f : I → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, Measurable[information (A n i)] (f i)) →
      (∀ i σ, f i σ ∈ Set.Icc (0:ℝ) 1) →
      Measurable[information (B n)] Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
      |(∫ σ, Y σ * ∏ i, f i σ ∂ν.toMeasure) -
        ∫ σ, Y σ * ∏ i, (ν.toMeasure[f i |
          MeasurableSpace.comap (sample S z a (b i) j n) inferInstance]) σ
          ∂ν.toMeasure| < ε := by
  let η := ε / ((Fintype.card I:ℝ) + 1)
  have hp : 0 < η := div_pos hε (by positivity)
  have he : (Fintype.card I:ℝ) * η < ε := by
    refine (mul_lt_mul_of_pos_right (lt_add_one _) hp).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  filter_upwards [eventually_all.mpr fun i => trial hS (ho i) η hp,
    eventually_all.mpr fun i => Distance.local_record hS z (hb i) (hu i)] with j hj hj'
  filter_upwards [eventually_all.mpr hj,eventually_all.mpr hj',hA,hB]
    with n hn hn' hnA hnB f Y hf hF hy hY
  have hm {U V : Set Site} (huv : U ⊆ V) : information U ≤ information V := by
    rw [Cell.information_eq,Cell.information_eq]
    exact StatisticalMechanics.CenterPlane.observed_mono huv
  exact (Replace.separate (μ := ν.toMeasure)
    (fun i => Cell.information_le (A n i)) (fun i => Cell.information_le (T n i))
    (fun i k hki => hm (hnA i k hki)) (fun i => (hn' i).comap_le)
    hf hF (fun i => hy.mono (hm (hnB i)) le_rfl) hY hp hn).trans_lt he

theorem sequence_mean (hS : IsRawField S)
    (hA : ∀ᶠ n in atTop, ∀ i j, j ≠ i → A n j ⊆ T n i)
    (hB : ∀ᶠ n in atTop, ∀ i, B n ⊆ T n i)
    (hb : ∀ i, Generates (D i) μ (b i))
    (hu : ∀ i, Contains (D i) a (fun n => A n i))
    (ho : ∀ i, Distance.One (fun n => A n i) (fun n => T n i) ν S z a (b i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ (f : I → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, Measurable[information (A n i)] (f i)) →
      (∀ i σ, f i σ ∈ Set.Icc (0:ℝ) 1) →
      Measurable[information (B n)] Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
      |(∫ σ, Y σ * ∏ i, f i σ ∂ν.toMeasure) -
        ∫ σ, Y σ * ∏ i, mean ν (b i) j (field S z (a n)) (f i)
          (sample S z a (b i) j n σ) ∂ν.toMeasure| < ε := by
  filter_upwards [sequence hS hA hB hb hu ho ε hε] with j hj
  filter_upwards [hj] with n hn f Y hf hF hy hY
  refine lt_of_eq_of_lt ?_ (hn f Y hf hF hy hY)
  congr 2
  refine integral_congr_ae ?_
  have hM : Measurable (field S z (a n)) := (lattice_scaled hS z (a n)).1
  filter_upwards [ae_all_iff.mpr fun i => mean_ae ν (b i) j hM
    ((hf i).mono (Cell.information_le _) le_rfl) (hF i)] with σ hσ
  exact congrArg (Y σ * ·) (Finset.prod_congr rfl fun i _ => hσ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end

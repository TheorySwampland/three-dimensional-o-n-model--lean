module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! # Prediction from several separated magnetic records

Each comparison keeps all the other regions and the remote
prediction target. First choose a common record length, then refine
the mesh while keeping that length fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open Critical Scaling MeasureTheory Filter
open Cell (information)
open Strong.Mesh (field)
open Block.Compact (Joint)
open Variation (project)
open Distance (sample)
open NonGaussian (betaChi)
open QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {A T : ℕ → I → Set Site} {B : ℕ → Set Site}
    {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {b : I → ℕ → Cut} {μ : FieldLaw 2} {D : I → Set (Point 2)}
    {Y : Field 2 → ℝ}

theorem information_mono {V W : Set Site} (h : V ⊆ W) :
    information V ≤ information W := by
  rw [Cell.information_eq,Cell.information_eq]
  exact StatisticalMechanics.CenterPlane.observed_mono h

theorem sequence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hA : ∀ᶠ n in atTop, ∀ i j, j ≠ i → A n j ⊆ T n i)
    (hB : ∀ᶠ n in atTop, ∀ i, B n ⊆ T n i)
    (hb : ∀ i, Generates (D i) μ (b i))
    (hu : ∀ i, Contains (D i) a (fun n => A n i))
    (hg : ∀ i, Distance.Gap (fun n => A n i) (fun n => T n i))
    (ho : ∀ i, Distance.One (fun n => A n i) (fun n => T n i) ν S z a (b i))
    (hy : Measurable Y) (hY : ∀ x, |Y x| ≤ 1)
    (hT : ∀ᶠ n in atTop, DependsOn (Y ∘ field S z (a n)) (B n)) :
    Union.Error ν S z a A b Y := by
  classical
  intro ε hε
  let δ := ε / (4 * (Fintype.card I:ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he : 4 * (Fintype.card I:ℝ) * δ < ε := by
    refine (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hj : ∀ᶠ j in atTop, ∀ i : I, ∀ᶠ n in atTop,
      Measurable[information (A n i)] (sample S z a (b i) j n) ∧
      ∃ K, Joint ν.toMeasure (information (A n i)) (information (T n i)) K ∧
        (∫ q, |K q - project ν.toMeasure (sample S z a (b i) j n) K q|
          ∂ν.toMeasure.prod ν.toMeasure) ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨_,_,K,hK⟩ := (hg i).densities hν
    have hk := hK.mono fun _ hn => hn.1
    filter_upwards [Distance.local_record hS z (hb i) (hu i),
      Distance.estimate hν hS (hg i) hk (ho i) δ hδ] with j hj hj'
    filter_upwards [hj,hj',hk] with n hn hn' hnK
    exact ⟨hn,K n,hnK,hn'.le⟩
  filter_upwards [hj] with j hj'
  filter_upwards [eventually_all.mpr hj',hA,hB,hT] with n hn hnA hnB hnT
  choose K hk he' using fun i => (hn i).2
  have hm := hy.comp (lattice_scaled hS z (a n)).1
  refine (bound (K := K) (fun i => Cell.information_le (A n i))
    (fun i => Cell.information_le (T n i))
    (fun i k hki => information_mono (hnA i k hki))
    (u := fun i => sample S z a (b i) j n)
    (fun i => (hn i).1) hk he' ?_ (fun _ => hY _) hm).trans_lt he
  exact fun i => Cell.measurable_local hm (hnT.mono (hnB i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end

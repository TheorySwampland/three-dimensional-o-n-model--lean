module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Distance.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! Each refresh leaves the other regions and the remote target
available. The record length is common to all the regions and
the mesh tail is chosen last. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Refresh

open Planar.Recovery
open Recovery.Block (Generates Contains Inside)
open Critical MeasureTheory Filter
open Cell (information)
open Strong.Mesh (field)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open Opening.Block.Distance (sample)
open StatisticalMechanics.PhaseDiagram
open Recovery.Block.Refresh (bound)
open QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {A T : ℕ → I → Set Site} {B : ℕ → Set Site}
    {t : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {b : I → ℕ → Cut} {μ : FieldLaw 2} {D : I → Set (Point 2)}
    {Y : Field 2 → ℝ}

theorem sequence (hS : IsRawField S)
    (hA : ∀ᶠ n in atTop, ∀ i j, j ≠ i → A n j ⊆ T n i)
    (hB : ∀ᶠ n in atTop, ∀ i, B n ⊆ T n i)
    (hb : ∀ i, Generates (D i) μ (b i))
    (hu : ∀ i, Contains (D i) a (fun n => A n i))
    (hg : ∀ i, Recovery.Block.Distance.Gap (fun n => A n i) (fun n => T n i))
    (ho : ∀ i, Opening.Block.Distance.One (fun n => A n i) (fun n => T n i) (fun n => XY.freeState (t n)) S z a (b i))
    (hy : Measurable Y) (hY : ∀ x, |Y x| ≤ 1)
    (hT : ∀ᶠ n in atTop, DependsOn (Y ∘ field S (fun _ => z n) (a n)) (B n)) :
    Union.Error (fun n => XY.freeState (t n)) S z a A b Y := by
  classical
  intro ε hε
  let δ := ε / (4 * (Fintype.card I:ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he : 4 * (Fintype.card I:ℝ) * δ < ε := by
    refine (mul_lt_mul_of_pos_right (lt_add_one _) hδ).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hj : ∀ᶠ j in atTop, ∀ i : I, ∀ᶠ n in atTop,
      Measurable[information (A n i)] (sample S z a (b i) j n) ∧
      ∃ K, Joint (XY.freeState (t n)).toMeasure (information (A n i)) (information (T n i)) K ∧
        (∫ q, |K q - project (XY.freeState (t n)).toMeasure (sample S z a (b i) j n) K q|
          ∂(XY.freeState (t n)).toMeasure.prod (XY.freeState (t n)).toMeasure) ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [Opening.Block.Distance.local_record hS z (hb i) (hu i),
      (ho i).projected hS (hg i) hδ] with j hj hj'
    filter_upwards [hj,hj'] with n hn hn'
    exact ⟨hn,hn'⟩
  filter_upwards [hj] with j hj'
  filter_upwards [eventually_all.mpr hj',hA,hB,hT] with n hn hnA hnB hnT
  choose K hk he' using fun i => (hn i).2
  have hm := hy.comp (lattice_scaled hS (fun _ => z n) (a n)).1
  refine (bound (K := K) (fun i => Cell.information_le (A n i))
    (fun i => Cell.information_le (T n i))
    (fun i k hki => Recovery.Block.Compact.Wall.information_mono (hnA i k hki))
    (u := fun i => sample S z a (b i) j n)
    (fun i => (hn i).1) hk he' ?_ (fun _ => hY _) hm).trans_lt he
  exact fun i => Cell.measurable_local hm (hnT.mono (hnB i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Refresh

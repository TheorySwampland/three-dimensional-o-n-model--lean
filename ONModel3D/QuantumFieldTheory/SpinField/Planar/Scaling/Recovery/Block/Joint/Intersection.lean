module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Pi
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Region
import Mathlib.Tactic.Choose

/-! # Conditional products on the union of separated regions

Insert one magnetic event per region and pull it out of that region's
prediction. Intersections of the events generate the magnetic record
of the open union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Cell (information)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

theorem masked {I : Type} [Fintype I] {Ξ : Type*} [m : MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {A : I → MeasurableSpace Ξ}
    {Y : I → Ξ → ℝ} {E : I → Set Ξ}
    (ha : ∀ i, A i ≤ m) (he : ∀ i, MeasurableSet[A i] (E i))
    (hy : ∀ i, Measurable (Y i)) (hY : ∀ i ξ, Y i ξ ∈ Set.Icc (0:ℝ) 1)
    (hm : (∫ ξ, ∏ i, (E i).indicator (Y i) ξ ∂ρ) =
      ∫ ξ, ∏ i, (ρ[(E i).indicator (Y i) | A i]) ξ ∂ρ) :
    (∫ ξ in ⋂ i, E i, ∏ i, Y i ξ ∂ρ) =
      ∫ ξ in ⋂ i, E i, ∏ i, (ρ[Y i | A i]) ξ ∂ρ := by
  have hs := MeasurableSet.iInter (fun i => ha i _ (he i))
  have eq (f : I → Ξ → ℝ) (ξ : Ξ) :
      (⋂ i, E i).indicator (fun x => ∏ i, f i x) ξ =
        ∏ i, (E i).indicator (f i) ξ := by
    by_cases h : ξ ∈ ⋂ i, E i
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (Set.mem_iInter.mp h i) _).symm)
    rw [Set.indicator_of_notMem h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt Set.mem_iInter.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hc (i) := condExp_indicator (m := A i)
    (Test.of_mem (ρ := ρ) (hy i) (hY i)).integrable (he i)
  rw [← integral_indicator hs,← integral_indicator hs]
  simp_rw [eq]
  refine hm.trans (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr hc] with ξ hξ
  exact Finset.prod_congr rfl fun i _ => hξ i

open NonGaussian (betaChi)
open Block.Unit (Rectangular)

variable {I : Type} [Fintype I] {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {D : I → Set (Point 2)} {W : I → ℕ → Ω → ℝ} {Y : I → Ξ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : ∀ i, Rectangular (D i))
    (he : Pairwise fun i j => Disjoint (closure (D i)) (closure (D j)))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hw : ∀ i n, Measurable (W i n)) (hW : ∀ i n σ, W i n σ ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ i, Measurable (Y i)) (hY : ∀ i ξ, Y i ξ ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ i, Tendsto (fun n => ∫ ξ, |W i n (π n ξ) - Y i ξ| ∂ρ) atTop (𝓝 0))
    (hn : ∀ᶠ n in atTop, ∀ i, Measurable[information (location (a n) ⁻¹' D i)] (W i n))

include hν hS ha h hμ hd he hp hl hG hg ht hw hW hy hY hc hn

theorem intersection (E : I → Set Ξ)
    (hE : ∀ i, MeasurableSet[MeasurableSpace.comap G (info (D i))] (E i)) :
    (∫ ξ in ⋂ i, E i, ∏ i, Y i ξ ∂ρ) = ∫ ξ in ⋂ i, E i,
      ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ ∂ρ := by
  have hA i := (MeasurableSpace.comap_mono (g := G) (info_le (D i))).trans hG.comap_le
  have h' i := insert_event hS hp hG hg ht (hw i) (hW i) (hy i) (hY i) (hc i)
    (hn.mono fun _ hh => hh i) (hE i)
  choose V hv hV hv' hn' using h'
  refine masked hA hE hy hY ?_
  refine remote hν hS ha h hμ hd he hp hl hG hg ht hv hV
    (fun i => (hy i).indicator (hA i _ (hE i))) ?_ hv' (eventually_all.mpr hn')
  intro i ξ
  by_cases hξ : ξ ∈ E i
  · rw [Set.indicator_of_mem hξ]
    exact hY i ξ
  simp [hξ]

theorem regional :
    ρ[fun ξ => ∏ i, Y i ξ | MeasurableSpace.comap G (info (⋃ i, D i))] =ᵐ[ρ]
      fun ξ => ∏ i, (ρ[Y i | MeasurableSpace.comap G (info (D i))]) ξ := by
  let A i := MeasurableSpace.comap G (info (D i))
  have ha' (i) : A i ≤ inferInstanceAs (MeasurableSpace Ξ) :=
    (MeasurableSpace.comap_mono (info_le _)).trans hG.comap_le
  have hf := (Test.prod (fun i => Test.of_mem (ρ := ρ) (hy i) (hY i))).integrable
  have hg' := (Test.prod (fun i => Test.conditional (ρ := ρ) (ha' i) (hy i) (hY i))).integrable
  rw [region (fun i => (hd i).open_set),MeasurableSpace.comap_iSup]
  refine (Pi.conditional ha' hf hg'
    (intersection hν hS ha h hμ hd he hp hl hG hg ht hw hW hy hY hc hn)).trans ?_
  have hm : Measurable[⨆ i, A i] (fun ξ => ∏ i, (ρ[Y i | A i]) ξ) :=
    Finset.measurable_fun_prod _ fun i _ =>
      stronglyMeasurable_condExp.measurable.mono (le_iSup A i) le_rfl
  rw [condExp_of_stronglyMeasurable (iSup_le ha') hm.stronglyMeasurable hg']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end

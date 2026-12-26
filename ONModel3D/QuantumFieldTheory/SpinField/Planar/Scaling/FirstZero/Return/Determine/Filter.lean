module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift.Space
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! For a sequence in a metrizable space the closure of its range has
a countable basis. Retain the ultrafilter's decision on each basic open
set and all tails. Every convergent sequence of indices along this
coarser filter then determines a limit for the filter itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

open Filter TopologicalSpace
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y]

private theorem basis_filter [SecondCountableTopology Y] (f : ℕ → Y) (U : Tail) :
    ∃ L : Filter ℕ, L.IsCountablyGenerated ∧ (U.val : Filter ℕ) ≤ L ∧ L ≤ atTop ∧
      ∀ (a : ℕ → ℕ) (y : Y), Tendsto a atTop L → Tendsto (f ∘ a) atTop (𝓝 y) →
        Tendsto f L (𝓝 y) := by
  classical
  let d (W : countableBasis Y) : Set ℕ :=
    if f ⁻¹' W.val ∈ U.val then f ⁻¹' W.val else (f ⁻¹' W.val)ᶜ
  let L : Filter ℕ := atTop ⊓ ⨅ W, 𝓟 (d W)
  have hu : (U.val : Filter ℕ) ≤ L := by
    refine le_inf U.property (le_iInf fun W => le_principal_iff.mpr ?_)
    change d W ∈ U.val
    unfold d
    split
    · assumption
    · exact Ultrafilter.compl_mem_iff_notMem.mpr ‹_›
  refine ⟨L, inferInstance, hu, inf_le_left, ?_⟩
  intro a y ha hy V hV
  obtain ⟨w, hw, hyw, hwV⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hV
  have hd : d ⟨w,hw⟩ ∈ L :=
    le_principal_iff.mp (inf_le_right.trans (iInf_le (fun W => 𝓟 (d W)) ⟨w,hw⟩))
  have hf : f ⁻¹' w ∈ L := by
    by_cases h : f ⁻¹' w ∈ U.val
    · exact (ite_eq_left h : d ⟨w,hw⟩ = f ⁻¹' w) ▸ hd
    · have hn : (f ⁻¹' w)ᶜ ∈ L := (ite_eq_right h : d ⟨w,hw⟩ = (f ⁻¹' w)ᶜ) ▸ hd
      obtain ⟨i,hi,hi'⟩ := ((ha.eventually_mem hn).and
        (hy.eventually_mem ((isOpen_of_mem_countableBasis hw).mem_nhds hyw))).exists
      exact (hi hi').elim
  exact mem_of_superset hf (Set.preimage_mono hwV)

theorem tail_filter [PseudoMetrizableSpace Y] (f : ℕ → Y) (U : Tail) :
    ∃ L : Filter ℕ, L.IsCountablyGenerated ∧ (U.val : Filter ℕ) ≤ L ∧ L ≤ atTop ∧
      ∀ (a : ℕ → ℕ) (y : Y), Tendsto a atTop L → Tendsto (f ∘ a) atTop (𝓝 y) →
        Tendsto f L (𝓝 y) := by
  let g : ℕ → closure (Set.range f) := fun n => ⟨f n, subset_closure (Set.mem_range_self n)⟩
  have := (Set.countable_range f).isSeparable.closure.secondCountableTopology
  obtain ⟨L,hL,hu,ht,he⟩ := basis_filter g U
  refine ⟨L,hL,hu,ht,fun a y ha hy => ?_⟩
  have hm : y ∈ closure (Set.range f) :=
    mem_closure_of_tendsto hy (Eventually.of_forall fun n => Set.mem_range_self (a n))
  exact tendsto_subtype_rng.mp (he a ⟨y,hm⟩ ha (tendsto_subtype_rng.mpr hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return

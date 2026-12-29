module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Magnetic information on a union of open regions

Each compact test on the union has a finite decomposition into
compact tests supported in the individual regions. The regions
may overlap and the family need not be finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (Window info record evaluate info_mono)
open scoped ContDiff Manifold

variable {I : Type} {D : I → Set (Point 2)}

theorem localize (hd : ∀ i, IsOpen (D i)) (f : Window (⋃ i, D i)) :
    ∃ (s : Finset I) (g : ∀ i : s, Window (D i.val)), ∑ i, (g i).val = f.val := by
  classical
  obtain ⟨s,hs⟩ := f.property.1.isCompact.elim_finite_subcover D hd f.property.2
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    (isClosed_tsupport ⇑f.val) (fun i : s => D i.val) (fun i => hd i.val) fun x hx => by
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  let g (i : s) : SpinTest 2 := (f.property.1.smul_left (f := ⇑(φ i))).toSchwartzMap
    ((φ i).contMDiff.contDiff.smul (f.val.smooth ⊤))
  have hg (i : s) : HasCompactSupport ⇑(g i) ∧ tsupport ⇑(g i) ⊆ D i.val :=
    ⟨f.property.1.smul_left (f := ⇑(φ i)),
      (tsupport_smul_subset_left (φ i) f.val).trans (hφ i)⟩
  refine ⟨s,fun i => ⟨g i,hg i⟩,?_⟩
  change ∑ i, g i = f.val
  apply SchwartzMap.ext
  intro x
  have he (i : s) : g i x = φ i x • f.val x := rfl
  simp only [sum_apply,he,← Finset.sum_smul]
  by_cases hx : f.val x = 0
  · rw [hx,smul_zero]
  have hp := φ.sum_eq_one (subset_tsupport _ hx)
  rw [finsum_eq_sum_of_fintype] at hp
  rw [hp,one_smul]

theorem region (hd : ∀ i, IsOpen (D i)) :
    info (⋃ i, D i) = ⨆ i, info (D i) := by
  refine le_antisymm ?_ (iSup_le fun i => info_mono (Set.subset_iUnion D i))
  let : MeasurableSpace (Field 2) := ⨆ i, info (D i)
  apply Measurable.comap_le
  refine Measurable.of_eval fun f => ?_
  obtain ⟨s,g,hg⟩ := localize hd f
  change Measurable (fun (u : Field 2) => u f.val)
  simp_rw [← hg,map_sum]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (evaluate (g i).property.1 (g i).property.2).mono
      (le_iSup (fun j => info (D j)) i.val) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end

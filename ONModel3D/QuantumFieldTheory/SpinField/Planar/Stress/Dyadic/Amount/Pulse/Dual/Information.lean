module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Projection

/-!
# Relative entropy of the four projected experiments

Appending two disjoint true windows to the common record multiplies
the reference law by the two independent sphere laws. The four-term
identity then identifies precisely the information left over after
forgetting the second window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical

open UniqueCFT.Entropy

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {S U V F : Finset Site} {D : Finset White.Tag} {μ : Grid.Law} (X : ℝ)

private theorem four_records (q : Readout S D Ω)
    (hμ : ResamplesWindow betaChi F μ) (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F)
    (hD : ∀ j ∈ D, j.1 ∈ F)
    (hsu : Disjoint S U) (hsv : Disjoint S V) (huv : Disjoint U V) :
    let p := White.law μ X
    let cost := fun J => Dual.cost White.same White.base p (White.labels J D)
    ENNReal.ofReal (cost (S ∪ V ∪ U)) + ENNReal.ofReal (cost S) =
      ENNReal.ofReal (cost (S ∪ V)) + ENNReal.ofReal (cost (S ∪ U)) +
      excess (p.map ((q.add V).add U).take) measurable_fst := by
  let p := White.law μ X
  let M := p.map ((q.add V).add U).take
  let ρ := White.base.map q.take
  have hρ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff q.measured.aemeasurable).mpr inferInstance
  have hf : M.fst = p.map (q.add V).take :=
    Measure.map_map (μ := p) measurable_fst ((q.add V).add U).measured
  have hf' : (p.map (q.add V).take).fst = p.map q.take :=
    Measure.map_map (μ := p) measurable_fst (q.add V).measured
  have hg : M.map (Prod.map Prod.fst id) = p.map (q.add U).take :=
    Measure.map_map (μ := p) (measurable_fst.prodMap measurable_id) ((q.add V).add U).measured
  have ht : Disjoint (S ∪ V) U := Finset.disjoint_union_left.mpr ⟨hsu,huv.symm⟩
  have h₀ := four M ρ (reference 2 V) (reference 2 U)
  have hv := Finset.union_subset hS hV
  have hu := Finset.union_subset hS hU
  rw [hf,hf',hg] at h₀
  have h₁ := ((q.add V).add U).kl X hμ (Finset.union_subset hv hU) hD
  have h₂ := (q.add V).kl X hμ hv hD
  have h₃ := (q.add U).kl X hμ hu hD
  rw [(q.add V).independent ht,q.independent hsv] at h₁
  rw [q.independent hsv] at h₂
  rw [q.independent hsu] at h₃
  dsimp only
  rw [← h₁, ← q.kl X hμ hS hD, ← h₂, ← h₃]
  exact h₀

variable {Y : Panel}

local instance table_standard {I : Type} [Fintype I] : StandardBorelSpace (I × Fin 2 → ℝ) := by
  have : Countable (I × Fin 2) := inferInstance
  exact StandardBorelSpace.pi_countable

theorem trueInfo_eq (hμ : ResamplesWindow betaChi F μ)
    (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F) (hY : Y.support ⊆ F)
    (hsu : Disjoint S U) (hsv : Disjoint S V) (huv : Disjoint U V) :
    trueInfo μ S U V (signal Y X) =
      ENNReal.ofReal (cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have hD : ∀ j ∈ entries Y, j.1 ∈ F := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hY hi
  have hs := four_records X (common Y S) hμ hS hU hV hD hsu hsv huv
  dsimp only at hs
  rw [cost_formula,trueInfo]
  refine recover (cost_nonneg X hμ (Finset.union_subset (Finset.union_subset hS hV) hU) hD)
    (cost_nonneg X hμ hS hD) (cost_nonneg X hμ (Finset.union_subset hS hV) hD)
    (cost_nonneg X hμ (Finset.union_subset hS hU) hD) ?_
  exact hs.trans (congrArg (_ + ·) (excess_congr measurable_fst (full Y S U V μ X)))


private theorem trim_le {I : Type} [Fintype I] {g : I × Fin 2 → Observable}
    (μ : Grid.Law) (S U V : Finset Site) (hg : ∀ i, Measurable (g i)) :
    trueInfo μ S U (V \ S) g ≤ trueInfo μ S U V g := by
  have : StandardBorelSpace (Pattern 2 S × (I × Fin 2 → ℝ)) := StandardBorelSpace.prod
  have : StandardBorelSpace ((Pattern 2 S × (I × Fin 2 → ℝ)) × Pattern 2 (V \ S)) :=
    StandardBorelSpace.prod
  let f : (Pattern 2 S × (I × Fin 2 → ℝ)) × Pattern 2 V →
      (Pattern 2 S × (I × Fin 2 → ℝ)) × Pattern 2 (V \ S) :=
    fun p => (p.1,fun i => p.2 ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩)
  have hf : Measurable f := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩ : ↥V)).comp measurable_snd)
  have h := map_excess_le ((μ.toMeasure.prod (Grid.noise I)).map (capture S U V g))
    hf measurable_fst
  refine (excess_congr measurable_fst ?_).trans_le h
  rw [Measure.map_map (hf.prodMap measurable_id) (measurable_capture _ _ _ hg)]
  rfl

theorem trim_eq {I : Type} [Fintype I] {g : I × Fin 2 → Observable}
    (μ : Grid.Law) (S U V : Finset Site) (hg : ∀ i, Measurable (g i)) :
    trueInfo μ S U V g = trueInfo μ S (U \ S) (V \ S) g := by
  apply le_antisymm (trueInfo_trim μ S U V hg)
  refine (trim_le μ S (U \ S) V hg).trans ?_
  rw [trueInfo_comm μ S (U \ S) _ hg,trueInfo_comm μ S U _ hg]
  exact trim_le μ S V U hg

theorem trueInfo_exact (hμ : ResamplesWindow betaChi F μ)
    (hS : S ⊆ F) (hU : U ⊆ F) (hV : V ⊆ F) (hY : Y.support ⊆ F)
    (huv : Disjoint U V) :
    trueInfo μ S U V (signal Y X) =
      ENNReal.ofReal (cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V)) := by
  have hsu : Disjoint S (U \ S) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h
  have hsv : Disjoint S (V \ S) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp h').2 h
  refine (trim_eq μ S U V (measurable_signal Y X)).trans ?_
  rw [trueInfo_eq X hμ hS (Finset.sdiff_subset.trans hU) (Finset.sdiff_subset.trans hV)
    hY hsu hsv (huv.mono Finset.sdiff_subset Finset.sdiff_subset),trim_cost]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal.Increasing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Reveal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record

/-! Finer digit records reveal the angles of a finite patch. Larger
finite plane layers reveal the angles outside any fixed finite patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Reveal

open MeasureTheory Set
open StatisticalMechanics CenterPlane
open StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open Recovery.Plane (ProjectionTransport)
open Plane (Bit place block layer word mem_block)
open Plane.Bridge (code_embedding)
open Plane.Bridge.Bits (table)

@[instance_reducible] def seen (A : Set Sweep.Site) := observed 2 (place '' A)

theorem seen_le (A : Set Sweep.Site) : seen A ≤ (inferInstance : MeasurableSpace (SpinConfiguration 2)) :=
  observed_le 2 _

theorem seen_mono : Monotone seen :=
  fun _ _ h => observed_mono (image_mono h)

theorem digits_sup (A : Finset Sweep.Site) : (⨆ m, table (block m A)) = seen A := by
  refine le_antisymm (iSup_le fun m E hE => ⟨hE.1,fun σ τ h => hE.2 σ τ ?_⟩) ?_
  · intro i hi
    simp only [word,h (place i.1) (mem_image_of_mem _ (mem_block.mp hi).1)]
  let w : MeasurableSpace (SpinConfiguration 2) := inferInstance
  let K := ⨆ m, table (block m A)
  have hspin (i : Sweep.Site) (hi : i ∈ A) :
      Measurable[K] (fun σ : SpinConfiguration 2 => σ (place i)) := by
    apply code_embedding.measurable_comp_iff.mp
    refine @Measurable.of_eval (SpinConfiguration 2) ℕ (fun _ => Bool) K _ _ fun k => ?_
    have hb : (i,k) ∈ block (k+1) A := mem_block.mpr ⟨hi,Nat.lt_succ_self k⟩
    have hw : Measurable[table (block (k+1) A)] (fun σ => word σ (i,k)) := by
      intro E hE
      exact ⟨((measurable_pi_apply (i,k)).comp Plane.measurable_word) hE,
        fun σ τ h => by rw [mem_preimage,mem_preimage,h _ hb]⟩
    exact hw.mono (le_iSup (fun m => table (block m A)) (k+1)) le_rfl
  have hkeep : @Measurable _ _ K w (keep (place '' (↑A : Set Sweep.Site)) XY.aligned) := by
    refine @Measurable.of_eval (SpinConfiguration 2) Site (fun _ => Spin 2) K _
      _ fun x => ?_
    by_cases h : x ∈ place '' (↑A : Set Sweep.Site)
    · simp only [keep_mem _ _ h]
      obtain ⟨i,hi,rfl⟩ := h
      exact hspin i hi
    simp only [keep,ContinuousMap.coe_mk,ite_eq_right h]
    exact measurable_const
  intro E hE
  have he : keep (place '' (↑A : Set Sweep.Site)) XY.aligned ⁻¹' E = E :=
    Set.ext fun σ => hE.2 _ _ (fun _ hx => keep_mem _ _ hx)
  rw [← he]
  exact hkeep hE.1

theorem digits (ν : Measure (SpinConfiguration 2)) [IsProbabilityMeasure ν]
    (A : Finset Sweep.Site) :
    ProjectionTransport ν ν ν (fun _ => id) id (fun m => table (block m A)) (seen A) :=
  increasing ν (fun m => Plane.Bridge.Bits.table_le (block m A))
    (fun _ _ h => Plane.Bridge.Bits.mono (Plane.block_mono h (Finset.Subset.refl _))) (digits_sup A)

private theorem outside_inter (n : ℕ) (A : Finset Sweep.Site) :
    place '' (↑(layer n \ A) : Set Sweep.Site) =
      (place '' (↑A : Set Sweep.Site)ᶜ) ∩ (box n : Set Site) := by
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hil,hiA⟩ := Finset.mem_sdiff.mp hi
    exact ⟨⟨i,hiA,rfl⟩,Plane.Weight.member.mpr hil⟩
  rintro ⟨⟨i,hiA,rfl⟩,hil⟩
  exact ⟨i,Finset.mem_sdiff.mpr ⟨Plane.Weight.member.mp hil,hiA⟩,rfl⟩

theorem outside_sup (A : Finset Sweep.Site) :
    (⨆ n, seen ↑(layer n \ A)) = seen (↑A : Set Sweep.Site)ᶜ := by
  simpa only [seen,outside_inter] using iSup_observed 2 (place '' (↑A : Set Sweep.Site)ᶜ)

theorem outside (ν : Measure (SpinConfiguration 2)) [IsProbabilityMeasure ν]
    (A : Finset Sweep.Site) :
    ProjectionTransport ν ν ν (fun _ => id) id (fun n => seen ↑(layer n \ A))
      (seen (↑A : Set Sweep.Site)ᶜ) := by
  apply increasing ν (fun _ => seen_le _) ?_ (outside_sup A)
  have hLayer : Monotone layer := by
    intro n m h x hx
    simp only [layer,Fintype.mem_piFinset,Finset.mem_Icc] at hx ⊢
    intro j
    have hj := hx j
    omega
  exact fun _ _ h => seen_mono (show (↑(layer _ \ A) : Set Sweep.Site) ⊆ ↑(layer _ \ A) from
    Finset.coe_subset.mpr (sdiff_le_sdiff_right (hLayer h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Reveal
end

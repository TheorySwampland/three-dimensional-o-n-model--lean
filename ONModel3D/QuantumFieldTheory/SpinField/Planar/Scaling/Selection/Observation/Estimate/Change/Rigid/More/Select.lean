module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Display
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Select

/-! # Count the exceptional neighborhoods of an arbitrary fixed set of probes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Mesh Mesh.Root
open Mesh.Root.Block
open QFTInfra.Foundation Height.Distance
open scoped Classical

open Posterior

def additional (m : ℕ) : ℕ := m * (box 4).card

variable {m : ℕ} {I : Type} [Fintype I] {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label} {c : Site} {L : ℕ} {R : ℝ}
    {T : Finset I} {S : Profile → I × Fin 2 → Observable}
    (h : Layout m N W ν r ω b j T S c R)

include h in
private theorem Layout.probe {i : I} (hi : i ∉ T)
    (hw : 20 * N.length b ≤ width L) :
    ∃ y : Site, ∀ v ∉ move (index c L y) (box 4), ∀ x a,
      DependsOn (S x (i,a)) (ball c L v 3 : Set Site)ᶜ := by
  obtain ⟨H,hH,hD⟩ := h.extra i hi
  by_cases ht : H.Nonempty
  · obtain ⟨y,hy⟩ := ht
    exact ⟨y,fun _ hv x a => (hH x a).mono fun _ hu hx =>
      hv (touch_index ((hD _ hu y hy).trans hw) hx)⟩
  exact ⟨0,fun _ _ x a => (hH x a).mono fun u hu => False.elim (ht ⟨u,hu⟩)⟩

include h in
private theorem Layout.exception (hw : 20 * N.length b ≤ width L) :
    ∃ bad : Finset Site, bad.card ≤ additional m ∧
      ∀ v ∉ bad, ∀ i ∉ T, ∀ x a, DependsOn (S x (i,a)) (ball c L v 3 : Set Site)ᶜ := by
  let F := Finset.univ \ T
  have hf : F.card ≤ m := by
    unfold F
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hcount := h.few
    omega
  choose y hy using fun i : ↥F => h.probe (Finset.mem_sdiff.mp i.property).2 hw
  let K := fun i : ↥F => move (index c L (y i)) (box 4)
  refine ⟨F.attach.biUnion K,?_,?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    have hk (i : ↥F) : (K i).card = (box 4).card := Finset.card_map ..
    simp only [hk,Finset.sum_const,Finset.card_attach,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hf
  intro v hv i hi
  let u : ↥F := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact hy u _ fun hm => hv (Finset.mem_biUnion.mpr ⟨u,Finset.mem_attach _ _,hm⟩)

include h in
theorem Layout.display (hw : 20 * N.length b ≤ width L) (hr : 1000 * (width L : ℝ) ≤ R) :
    ∃ (bad : Finset Site) (A : Site → Finset I), bad.card ≤ additional m ∧
      Display N W ν r ω b j c L (count L R) bad A S := by
  obtain ⟨bad,hbad,he⟩ := h.exception hw
  let A := fun v => T.filter fun i => touches N r ω c L v (j i)
  have hf (a) : N.length a ≤ width L := by
    linarith [h.comparable a b,N.length_four b]
  refine ⟨bad,A,hbad,h.measurable,?_,?_,?_,?_⟩
  · intro x u
    by_cases hu : u.1 ∈ T
    · rw [h.ordinary x u hu,kept,ite_eq_left hu]
      exact local_channel W ν r N.hk (N.length_four _) (hf _) _ _ _ _ _
    obtain ⟨H,hH,hD⟩ := h.extra u.1 hu
    exact ⟨H,hH x u.2,fun y hy z hz => (hD y hy z hz).trans hw⟩
  · intro v hv _
    refine ⟨h.comparable,hf,fun x hx => h.inside x (interior_bound hr hv le_rfl hx),
      h.distinct.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
      fun _ hu => (Finset.mem_filter.mp hu).2,?_⟩
    rintro i hi ⟨x,hx,hx'⟩
    obtain ⟨u,hu,rfl⟩ := h.full i hi x hx (interior_bound hr hv (by decide) hx')
    exact ⟨u,Finset.mem_filter.mpr ⟨hu,x,hx,hx'⟩,rfl⟩
  · intro v _ _ x u hu
    have ht := (Finset.mem_filter.mp hu).1
    rw [h.ordinary x u ht,kept,ite_eq_left ht,kept,ite_eq_left hu]
  · intro v _ hv x u hu
    by_cases ht : u.1 ∈ T
    · rw [h.ordinary x u ht,kept,ite_eq_left ht]
      exact (N.channel_support_level W ν r ω (j u.1) _ none u.2).mono
        fun y hy hy' => hu (Finset.mem_filter.mpr ⟨ht,y,hy,hy'⟩)
    exact he v hv u.1 ht x u.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More
end

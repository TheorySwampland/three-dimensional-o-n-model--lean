module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Footprint

/-! The magnetic rectangle record is recovered by strong observations
inside a compact subwindow. Weak localization puts every such event
in the completed footprint. Finite unions give the covering property
needed by the diagonal sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Set
open Equator.Contact.Outer.Multiply (rectangleRecord rectangleRecord_le patch_le_rectangleRecord
  mem_unit footprint_le_rectangle_join)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Contact (compact_rectangle)
open Planar.Recovery.Plane.Footprint (J completed completed_J completed_le exists_open_inside)
open Planar.Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Strong.Mesh (field)
open scoped RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hi : Opening.Expands r)

include r hS hβ hi

theorem rectangleRecord_le_footprint
    {U E : Set ℂ} (hUE : U ⊆ E) (hE : IsOpen E) :
    rectangleRecord μ U ≤ J μ E := by
  classical
  refine iSup_le fun u => iSup_le fun v => iSup_le fun ⟨hre,him,hUV⟩ => ?_
  intro A hA
  obtain ⟨V,hoV,hcV,hKV,hVE⟩ := exists_open_inside (compact_rectangle u v) hE (hUV.trans hUE)
  have hAV : MeasurableSet[rectangleRecord μ V] A := patch_le_rectangleRecord hre him hKV _ hA
  have hAm : MeasurableSet A := completed_le μ _ A hA
  let f : Field 2 → ℝ := A.indicator fun _ => 1
  have hfm : Measurable[rectangleRecord μ V] f := measurable_const.indicator hAV
  have hfB (φ : Field 2) : 0 ≤ f φ ∧ f φ ≤ 1 := by
    by_cases hφ : φ ∈ A <;> simp [f,hφ]
  have hf : MemLp f 2 μ.toMeasure := mem_unit (hfm.mono (rectangleRecord_le μ V) le_rfl) hfB
  let x := hf.toLp f
  have hxV : x ∈ lpMeas ℝ ℝ (rectangleRecord μ V) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f,hfm.stronglyMeasurable,hf.coeFn_toLp⟩
  obtain ⟨F,hF,hlim⟩ := Arm.Exhaust.rectangleRecord_reached r hi hoV hxV
  let U₀ := Ultrafilter.of (atTop : Filter ℕ)
  have hU₀ : (U₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hobs : x ∈ Opening.Exterior.observations r U₀ (fun i => sites (a i) V) := by
    have ht := hlim.mono_left hU₀
    refine ⟨F,‖Transport.embed r.field x‖+1,ht.norm.eventually_le_const ?_,.of_forall hF,?_⟩
    · exact lt_add_one _
    intro y
    rw [← (Transport.embed r.field).inner_map_map y x]
    exact tendsto_const_nhds.inner ht
  have hIn := Opening.Exterior.localize_rows r hS hβ hU₀
    (hcV.isBounded.subset subset_closure) hE hVE hobs
  have hx : x ∈ lpMeas ℝ ℝ (J μ E) 2 μ.toMeasure :=
    Opening.inside_le r hS hβ E (subset_closure hIn)
  obtain ⟨w,hw,hxw⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  let B := w ⁻¹' Ioi (1/2 : ℝ)
  have hB : MeasurableSet[J μ E] B := hw.measurable measurableSet_Ioi
  have hAB : ∀ᵐ φ ∂μ.toMeasure, φ ∈ A ↔ φ ∈ B := by
    filter_upwards [hf.coeFn_toLp.symm.trans hxw] with φ hφ
    change f φ = w φ at hφ
    have he : φ ∈ B ↔ (1/2 : ℝ) < f φ := by
      change (1/2 : ℝ) < w φ ↔ (1/2 : ℝ) < f φ
      rw [hφ]
    rw [he]
    by_cases hφA : φ ∈ A <;> norm_num [f,hφA]
  have hAc : MeasurableSet[completed μ (J μ E)] A := ⟨⟨B,hB,hAB⟩,hAm⟩
  rwa [completed_J] at hAc

private theorem cover_two {O₁ O₂ E : Set ℂ} (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (hE : E ⊆ O₁ ∪ O₂) :
    J μ E ≤ J μ O₁ ⊔ J μ O₂ := by
  rcases (O₁ ∪ O₂).eq_empty_or_nonempty with hn' | hne
  · exact (Planar.Recovery.Plane.Footprint.J_mono (hE.trans (hn' ▸ empty_subset _))).trans le_sup_left
  · exact (footprint_le_rectangle_join μ h₁ h₂ hE hne).trans (sup_le_sup
      (rectangleRecord_le_footprint r hS hβ hi Subset.rfl h₁)
      (rectangleRecord_le_footprint r hS hβ hi Subset.rfl h₂))

theorem cover_finite {ι : Type} (s : Finset ι) (O : ι → Set ℂ) (E : Set ℂ) (hs : s.Nonempty)
    (ho : ∀ i ∈ s, IsOpen (O i)) (hE : E ⊆ ⋃ i ∈ s, O i) : J μ E ≤ ⨆ i ∈ s, J μ (O i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing E with
  | singleton i =>
    refine (Planar.Recovery.Plane.Footprint.J_mono (hE.trans ?_)).trans
      (le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl)
    simp
  | cons i s _hi hs ih =>
    have hU : IsOpen (⋃ k ∈ s, O k) :=
      isOpen_biUnion fun k hk => ho k (Finset.mem_cons_of_mem hk)
    have hE' : E ⊆ O i ∪ ⋃ k ∈ s, O k := by
      intro w hw
      obtain ⟨k,hk,hw⟩ := mem_iUnion₂.mp (hE hw)
      rcases Finset.mem_cons.mp hk with rfl | hk
      · exact Or.inl hw
      · exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hw⟩)
    refine (cover_two r hS hβ hi (ho i (Finset.mem_cons_self i s)) hU hE').trans
      (sup_le (le_iSup₂_of_le i (Finset.mem_cons_self i s) le_rfl) ?_)
    exact (ih _ (fun k hk => ho k (Finset.mem_cons_of_mem hk)) Subset.rfl).trans
      (iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_cons_of_mem hk) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Frame
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Span

/-! Small separated rectangles generate the test vectors used to
localize a magnetic reading. Finite labels of each rectangle record
can be read in square mean on the thermal lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set Bornology
open Recovery.Plane.Contact (compact_rectangle sampledInformation)
open Recovery.Plane.Footprint (patchGerm completed_le)
open Recovery.Plane.Local (rectangle)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Surface.Plane.Arm.Exhaust (rectangleRecord_square)
open Redraw (flag)
open Redraw.Score (pick pick_fiber pick_square)
open scoped Topology

/-- A closed real subspace containing the indicators of finite intersections of small
rectangle germ events also contains the closure of the piece readings. -/
theorem pieces_span {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2} {β : ℕ → Band}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {D : Set ℂ} {δ : ℝ} {W : Submodule ℝ (Lp ℝ 2 μ.toMeasure)}
    (hW : IsClosed (W : Set (Lp ℝ 2 μ.toMeasure)))
    (hInter : ∀ (I : Type) [Finite I] (u v : I → ℂ),
      (∀ i, (u i).re ≤ (v i).re) → (∀ i, (u i).im ≤ (v i).im) →
      (∀ i, rectangle (u i) (v i) ⊆ D) → (∀ i, Metric.diam (rectangle (u i) (v i)) < δ) →
      ∀ (A : I → Set (Field 2)), (∀ i, MeasurableSet[patchGerm μ (rectangle (u i) (v i))] (A i)) →
      ∀ hA : MeasurableSet (⋂ i, A i),
        indicatorConstLp 2 hA (measure_ne_top μ.toMeasure _) (1 : ℝ) ∈ W)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ closure (pieces r D δ)) : x ∈ W := by
  classical
  refine closure_minimal (fun y hy => ?_) hW hx
  obtain ⟨I,hI,u,v,hre,him,hd,hD,hδ,l,hl,hk,e,A,C,f,he,hA,hb,hf,hw⟩ := hy
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  let _ : l.NeBot := hl
  let J (i : I) := patchGerm μ (rectangle (u i) (v i))
  have hJ (i : I) : J i ≤ instMeasurableSpaceField 2 := completed_le μ _
  have hspan : lpMeas ℝ ℝ (⨆ i, J i) 2 μ.toMeasure ≤ W := by
    refine lpMeas_iSup_le_of_inter J hJ hW ?_
    intro s G hG hGs
    let K := {i : I // i ∈ s}
    have heq : (⋂ i : K, G i.1) = ⋂ i ∈ s, G i := by
      ext σ
      simp only [Set.mem_iInter]
      exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.1 i.2⟩
    have hGK : MeasurableSet (⋂ i : K, G i.1) := heq.symm ▸ hGs
    have h := hInter K (u ∘ Subtype.val) (v ∘ Subtype.val)
      (fun i => hre i.1) (fun i => him i.1) (fun i => hD i.1) (fun i => hδ i.1)
      (G ∘ Subtype.val) (fun i => hG i.1 i.2) hGK
    have hEq :
        indicatorConstLp 2 hGK (measure_ne_top μ.toMeasure _) (1 : ℝ) =
          indicatorConstLp 2 hGs (measure_ne_top μ.toMeasure _) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hGK) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hGs) (c := (1 : ℝ))] with σ h₁ h₂
      rw [h₁,h₂,heq]
    exact hEq ▸ h
  exact hspan (Opening.Joint.separate_reading r hS hR.fine hre him hd (iSup_le hJ) (le_iSup J)
    (rectangles_limit r hS hR hre him hd
      (k := id) (tendsto_id.mono_left hk) he hA hb hf hw))

section Group

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}

/-- For a common small width, every weak limit has a separated pair of
open records containing the prescribed compact regions. -/
theorem pieces_grouped (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {C Z : Set ℂ} (hC : IsCompact C) (hZ : IsCompact Z) (hCZ : Disjoint C Z) :
    ∃ δ > 0, ∀ {D : Set ℂ} {y : Lp ℝ 2 μ.toMeasure}, y ∈ pieces r D δ →
      ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsBounded U ∧ IsBounded V ∧
        Disjoint (closure U) (closure V) ∧ C ⊆ U ∧ Z ⊆ V ∧
        y ∈ lpMeas ℝ ℝ (rectangleRecord μ U ⊔ rectangleRecord μ V) 2 μ.toMeasure := by
  classical
  obtain ⟨δ,hδ,hgroup⟩ := groups hC hZ hCZ
  refine ⟨δ,hδ,fun {D y} hy => ?_⟩
  obtain ⟨I,hI,u,v,hre,him,hd,_,hwidth,l,hl',hk,e,A,R,f,he,hA,hb,hf,hw⟩ := hy
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  let _ : l.NeBot := hl'
  obtain ⟨U,V,hoU,hoV,hbU,hbV,hdUV,hCU,hZV,hrect⟩ :=
    hgroup (fun i => rectangle (u i) (v i)) (fun i => compact_rectangle _ _) hd hwidth
  refine ⟨U,V,hoU,hoV,hbU,hbV,hdUV,hCU,hZV,?_⟩
  have hr (i : I) : patchGerm μ (rectangle (u i) (v i)) ≤ rectangleRecord μ U ⊔ rectangleRecord μ V :=
    (hrect i).elim
      (fun hi => (patch_le_rectangleRecord (hre i) (him i) hi).trans le_sup_left)
      (fun hi => (patch_le_rectangleRecord (hre i) (him i) hi).trans le_sup_right)
  exact Opening.Joint.separate_reading r hS hR.fine hre him hd
    (sup_le (rectangleRecord_le μ U) (rectangleRecord_le μ V)) hr
    (rectangles_limit r hS hR hre him hd
      (k := id) (tendsto_id.mono_left hk) he hA hb hf hw)

end Group

section Label

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {β : ℕ → Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {F : LatticeFamily}
    {z : ℕ → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ β μ π G (fun n => field F (fun _ => z n) (a n)))
    {U : Set ℂ}

/-- The original-lattice readout converges on every indicator of the finite label. -/
theorem rectangleRecord_label (h : Expands R) (hU : IsOpen U)
    {I : Type*} [Fintype I] [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ i, MeasurableSet[rectangleRecord μ U] (L ⁻¹' {i})) :
    ∃ A : ℕ → SpinConfiguration 2 → I,
      (∀ n i, MeasurableSet[sampledInformation (a n) U] (A n ⁻¹' {i})) ∧
      ∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L (G x))) := by
  let _ : IsProbabilityMeasure ρ := ⟨by
    have he := Measure.map_apply (μ := ρ) (R.mesh 0).measurable (s := Set.univ) MeasurableSet.univ
    rw [(R.mesh 0).map_eq, Set.preimage_univ] at he
    simpa only [measure_univ] using he.symm⟩
  have hm (i : I) : Measurable[rectangleRecord μ U] (fun φ => flag i (L φ)) :=
    Measurable.ite (hL i) measurable_const measurable_const
  have hi (i : I) : MemLp (fun φ => flag i (L φ)) 2 μ.toMeasure := by
    refine MemLp.of_bound ((hm i).mono (rectangleRecord_le μ U) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => ?_)
    unfold flag
    split_ifs <;> norm_num
  choose p hp hS using fun i => rectangleRecord_square R h hU (hm i) (hi i)
  let A (n : ℕ) (ω : SpinConfiguration 2) := pick (L 0) (fun i => p i n ω)
  refine ⟨A,fun n => pick_fiber (L 0) (fun ω i => p i n ω) (fun i => hp i n),?_⟩
  exact pick_square (L 0) (fun n i => ((hp i n).mono (Recovery.Cell.information_le _) le_rfl).comp
    (R.mesh n).measurable) hS

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end

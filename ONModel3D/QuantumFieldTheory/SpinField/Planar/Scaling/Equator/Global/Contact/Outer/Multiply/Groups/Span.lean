module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Span.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Piece

/-! Finite intersections of small rectangle germ events determine a closed subspace
containing all limits of piece readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory Set
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (pieces separate_reading)
open Recovery.Plane.Footprint (patchGerm completed_le)
open Recovery.Plane.Local (rectangle)
open Recovery.Strong.Mesh (field)
open scoped Topology

/-- A closed real subspace containing the indicators of finite intersections of small
rectangle germ events also contains the closure of the piece readings. -/
theorem pieces_span {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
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
  exact hspan (separate_reading r hν hS ha hre him hd (iSup_le hJ) (le_iSup J)
    (r.rectangles_limit hν hS ha hlim hμ hre him hd
      (k := id) (tendsto_id.mono_left hk) he hA hb hf hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end

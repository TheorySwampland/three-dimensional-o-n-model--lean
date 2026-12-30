module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere

/-! A common Gram form transfers all vectors by their scalar products.
In the closed span of the radial tests the transfer preserves every
energy cutoff, including an eigenvalue exactly at the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge

open Submodule Set
open scoped InnerProductSpace

variable {E H I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u : I → E} {v : I → H}

def spanOf (u : I → E) := (span ℝ (range u)).topologicalClosure

theorem mem_spanOf (u : I → E) (i) : u i ∈ spanOf u :=
  (span ℝ (range u)).le_topologicalClosure (subset_span ⟨i,rfl⟩)

theorem spanOf_le {A : Submodule ℝ E} (hc : IsClosed (A : Set E))
    (ha : ∀ i, u i ∈ A) : spanOf u ≤ A :=
  topologicalClosure_minimal _ (span_le.mpr (range_subset_iff.mpr ha)) hc

theorem spanOf_zero {x : E} (hx : x ∈ spanOf u) (h : ∀ i, ⟪x,u i⟫_ℝ = 0) : x = 0 := by
  have hle : spanOf u ≤ (innerSL ℝ x).ker :=
    spanOf_le (innerSL ℝ x).isClosed_ker h
  exact inner_self_eq_zero.mp (show ⟪x,x⟫_ℝ = 0 from hle hx)

theorem spanOf_invariant {T : E →L[ℝ] E} (h : ∀ i, T (u i) ∈ spanOf u) :
    ∀ x ∈ spanOf u, T x ∈ spanOf u := by
  have hle : spanOf u ≤ (spanOf u).comap T.toLinearMap :=
    spanOf_le ((isClosed_topologicalClosure _).preimage T.continuous) h
  exact fun _ hx => hle hx

variable [CompleteSpace E] [CompleteSpace H]

theorem represent (v : I → H) (u : I → E)
    (h : ∀ i j, ⟪u i,u j⟫_ℝ = ⟪v i,v j⟫_ℝ) :
    ∃ R : H →L[ℝ] E, (∀ x, R x ∈ spanOf u) ∧
      ∀ x i, ⟪R x,u i⟫_ℝ = ⟪x,v i⟫_ℝ := by
  let L := spanOf u
  let : CompleteSpace L := (isClosed_topologicalClosure _).completeSpace_coe
  let a (i : I) : L := ⟨u i,mem_spanOf u i⟩
  have ht (x : L) (hx : ∀ i, ⟪x,a i⟫_ℝ = 0) : x = 0 :=
    Subtype.ext (spanOf_zero x.property hx)
  obtain ⟨W,hw⟩ := Thermal.Exclusion.Detection.Positive.Disk.transport a v ht
    (fun i j => (h i j).symm)
  let T := W.toContinuousLinearMap
  refine ⟨L.subtypeL.comp T.adjoint,fun x => (T.adjoint x).property,fun x i => ?_⟩
  change ⟪T.adjoint x,a i⟫_ℝ = _
  rw [T.adjoint_inner_left,← hw]
  rfl

omit [CompleteSpace E] [CompleteSpace H] in
theorem intertwines {T : H →L[ℝ] H} {A : E →L[ℝ] E}
    (hT : T.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    (hn : ∀ i, ∃ j, T (v i) = v j ∧ A (u i) = u j)
    {R : H →L[ℝ] E} (hr : ∀ x, R x ∈ spanOf u)
    (hp : ∀ x i, ⟪R x,u i⟫_ℝ = ⟪x,v i⟫_ℝ) (x : H) :
    A (R x) = R (T x) := by
  have hm (i) : A (u i) ∈ spanOf u := by
    obtain ⟨j,_,hj⟩ := hn i
    exact hj.symm ▸ mem_spanOf u j
  refine sub_eq_zero.mp (spanOf_zero ((spanOf u).sub_mem (spanOf_invariant hm _ (hr x))
    (hr _)) fun i => ?_)
  obtain ⟨j,hj,hj'⟩ := hn i
  rw [inner_sub_left,hp]
  change ⟪A.toLinearMap (R x),u i⟫_ℝ - ⟪T.toLinearMap x,v i⟫_ℝ = 0
  rw [hA,hT,ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_coe,hj,hj',hp,sub_self]

open QFTInfra.CFT
open Stress Stress.Insertion.Radial
open Selection.Threshold (Fiber band)
open Module.End (mem_eigenspace_iff)

variable {I : Type*} {P : Fiber} [CompleteSpace P.E]
    {G : ScalarStressKernel 2 (Fin 2)} {Δ e : ℝ} {u : I → Space G Δ} {v : I → P.E}

omit [CompleteSpace P.E] in
theorem maps_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {R : P.E →L[ℝ] Space G Δ}
    (hs : ∀ x, flow G Δ (Real.exp (-1)) (R x) = R (P.heat x)) :
    band P.heat e ≤ (Stress.Insertion.Radial.Band G Δ e).comap R.toLinearMap := by
  refine iSup_le fun d x hx => ?_
  have he : P.heat x = Real.exp (-d.val) • x := mem_eigenspace_iff.mp hx
  change R x ∈ Stress.Insertion.Radial.Band G Δ e
  refine Stress.Insertion.Radial.band_mono d.property ((Sphere.level_iff hc hb).mp ?_).band
  refine mem_eigenspace_iff.mpr ?_
  change flow G Δ (Real.exp (-1)) (R x) = _
  rw [hs,he,map_smul]

theorem representation (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : ∀ i j, ⟪u i,u j⟫_ℝ = ⟪v i,v j⟫_ℝ)
    (hn : ∀ i, ∃ j, P.heat (v i) = v j ∧ flow G Δ (Real.exp (-1)) (u i) = u j) :
    ∃ R : P.E →L[ℝ] Space G Δ, (∀ x, R x ∈ spanOf u) ∧
      (∀ x i, ⟪R x,u i⟫_ℝ = ⟪x,v i⟫_ℝ) ∧
      ∀ {s x}, x ∈ band P.heat s → R x ∈ Stress.Insertion.Radial.Band G Δ s := by
  obtain ⟨R,hr,hp⟩ := represent v u h
  have ht : UnitRadius (Real.exp (-1)) :=
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr zero_le_one)⟩
  have hs := intertwines P.symmetric (flow_symm hc hb ht) hn hr hp
  exact ⟨R,hr,hp,fun {_ _} hx => maps_band hc hb hs (P := P) hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge
end

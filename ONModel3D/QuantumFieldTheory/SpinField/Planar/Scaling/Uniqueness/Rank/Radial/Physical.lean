module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Detect

/-!
# The magnetic window in a physical fiber

Filter the preparations in the magnetic space before applying the
isometry. Only the physical cubic sector has to lift back to the
symmetric preparations. Heat estimates outside the image play no role.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family

open Submodule Set Module Module.End
open Selection.Threshold Selection.Threshold.Transport
open scoped InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

include h in
theorem cyclic_le (x : X) : Cut.cyclic (T x) (u x) ≤ C x := by
  refine topologicalClosure_minimal _ (span_le.mpr ?_) (h.closed x)
  rintro _ ⟨⟨n,i⟩,rfl⟩
  change (T x ^ n) (u x i) ∈ C x
  induction n with
  | zero => simpa using h.mem x i
  | succ n ih =>
    rw [pow_succ']
    exact h.invariant x _ ih

include h in
theorem table :
    ∃ w : ∀ x, ℕ × I → E x, Cut.Table T (Real.exp (-3)) C w := by
  let : ∀ x, FiniteDimensional ℝ (band (T x) 4) := fun x => h.finite x 4
  exact Cut.table_of_detection h.heat h.moments h.cyclic_le
    (fun x e he => h.separates x e he.1)

variable (F : X → Fiber) (J : ∀ x, E x →ₗᵢ[ℝ] (F x).E)
    (hT : ∀ x v, (F x).heat (J x v) = J x (T x v))
    (hC : ∀ x, ∀ v ∈ C x, J x v ∈ (F x).magnetic ⊓ (F x).invariant)
    (hphysical : ∀ x, (F x).cubic ≤ (C x).map (J x).toLinearMap)

section
omit [TopologicalSpace X]

include hT in
theorem comap_level (x : X) (d : ℝ) :
    (level (F x).heat d).comap (J x).toLinearMap = level (T x) d := by
  ext v
  simp only [mem_comap,level,mem_eigenspace_iff,ContinuousLinearMap.coe_coe,
    LinearIsometry.coe_toLinearMap,hT,← map_smul,(J x).injective.eq_iff]

include hT hC hphysical in
theorem map_cubic (x : X) :
    (C x ⊓ level (T x) 3).map (J x).toLinearMap = (F x).cubic := by
  rw [← comap_level F J hT x,← map_inf_eq_map_inf_comap]
  exact le_antisymm (inf_le_inf_right _ (show (C x).map (J x).toLinearMap ≤
    (F x).magnetic ⊓ (F x).invariant from by
      rintro _ ⟨v,hv,rfl⟩
      exact hC x v hv)) (le_inf (hphysical x) inf_le_right)

include hT hC hphysical in
theorem multiplicity (x : X) :
    (F x).multiplicity = finrank ℝ ↥(C x ⊓ level (T x) 3) := by
  unfold Fiber.multiplicity
  rw [← map_cubic F J hT hC hphysical x]
  exact (equivMapOfInjective (J x).toLinearMap (J x).injective _).finrank_eq.symm

end

include h hT hC hphysical in
theorem window : Nonempty (Window F (ℕ × I)) := by
  obtain ⟨w,hw⟩ := h.table
  let A := Cut.offset (fun x => (F x).heat) (Real.exp (-3))
  have ha (x) (v : E x) : A x (J x v) = J x (Cut.offset T (Real.exp (-3)) x v) := by
    change (F x).heat (J x v) - Real.exp (-3) • J x v = J x (T x v - Real.exp (-3) • v)
    rw [hT,map_sub,map_smul]
  have hs (x) : span ℝ (range (J x ∘ w x)) =
      (span ℝ (range (w x))).map (J x).toLinearMap := by
    rw [map_span,← range_comp]
    rfl
  refine ⟨⟨fun x => J x ∘ w x,A,?_,?_,?_,?_⟩⟩
  · intro x
    rw [hs]
    let := hw.finite x
    infer_instance
  · exact fun i j => (hw.gram i j).congr fun x => ((J x).inner_map_map _ _).symm
  · refine fun i j => (hw.shifted i j).congr fun x => ?_
    rw [Function.comp_apply,Function.comp_apply,ha,ha,(J x).inner_map_map]
  · intro x
    rw [← show level (F x).heat 3 = LinearMap.ker (A x) from eigenspace_def]
    rw [hs,map_inf_eq_map_inf_comap,comap_level F J hT,
      ← map_cubic F J hT hC hphysical x]
    exact congrArg (Submodule.map (J x).toLinearMap)
      ((congrArg (span ℝ (range (w x)) ⊓ ·) eigenspace_def).trans (hw.kernel x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
end

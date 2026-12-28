module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Local

/-! Local constancy of the multiplicity of a fixed heat eigenvalue
from magnetic scalar products. The spectral window can have arbitrarily
large finite dimension as the underlying law varies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

open Filter Module Submodule Set
open scoped Topology InnerProductSpace

variable {I X : Type*}

private theorem image_span {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : I → V) (T : V →ₗ[ℝ] V) :
    (span ℝ (range w)).map T = span ℝ (range fun i => T (w i)) := by
  rw [map_span]
  apply congrArg (span ℝ)
  ext v
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨w i,mem_range_self _,rfl⟩

theorem dimension {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (w : I → V) (T : V →ₗ[ℝ] V) [FiniteDimensional ℝ (span ℝ (range w))] :
    finrank ℝ (span ℝ (range fun i => T (w i))) +
      finrank ℝ ↥(span ℝ (range w) ⊓ LinearMap.ker T) =
        finrank ℝ (span ℝ (range w)) := by
  let U := span ℝ (range w)
  have he := (T.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker (T.domRestrict U)),
    LinearMap.ker_domRestrict, map_comap_subtype] at he
  rw [← image_span]
  exact he

variable [TopologicalSpace X] [BaireSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

theorem kernel (w : ∀ x, I → E x) (T : ∀ x, E x →ₗ[ℝ] E x)
    (hf : ∀ x, FiniteDimensional ℝ (span ℝ (range (w x))))
    (hc : ∀ i j, Continuous (fun x => ⟪w x i,w x j⟫_ℝ))
    (ht : ∀ i j, Continuous (fun x => ⟪T x (w x i),T x (w x j)⟫_ℝ)) :
    Dense {x | ∀ᶠ y in 𝓝 x,
      finrank ℝ ↥(span ℝ (range (w y)) ⊓ LinearMap.ker (T y)) =
      finrank ℝ ↥(span ℝ (range (w x)) ⊓ LinearMap.ker (T x))} := by
  let v := fun (x : X) (i : I) => T x (w x i)
  have hv (x) : FiniteDimensional ℝ (span ℝ (range (v x))) := by
    let := hf x
    unfold v
    rw [← image_span]
    infer_instance
  refine (dense _ _ (lower w hf hc) (lower v hv ht)).mono ?_
  intro x hx
  filter_upwards [hx] with y h
  let := hf x
  let := hf y
  have h₁ := dimension (w x) (T x)
  have h₂ := dimension (w y) (T y)
  dsimp only [v] at h
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Isolated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Row

/-! Along an isolated stationary arc a square family of convergent
scalar readings has full generic rank. All row operations take place
in the actual image of the observation algebra, so the constructed
direction can be used in the formal flow. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open Selection.Terminal Selection.Geometric Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β α : Type} [Fintype ι] [DecidableEq ι] [CommRing α] [Algebra ℂ α]

theorem independent_image (φ : α →ₐ[ℂ] Series) (r : β → ι → α)
    (h : ∀ u : ι → α, (∀ b, ∑ i, φ (u i) * φ (r b i) = 0) → ∀ i, φ (u i) = 0) :
    ∃ z : ι → β, (Matrix.of (fun i j => φ (r (z i) j))).det ≠ 0 := by
  let s (b : β) (i : ι) : φ.range := ⟨φ (r b i),φ.mem_range_self _⟩
  let e := φ.range.val.toRingHom
  have hs (b i) : e (s b i) = φ (r b i) := rfl
  have hi (x : ι → φ.range) (hx : ∀ b, s b ⬝ᵥ x = 0) : x = 0 := by
    choose u hu using fun i => (φ.mem_range.mp (x i).property)
    have he (i) : e (x i) = φ (u i) := (hu i).symm
    have hh (b) : ∑ i, φ (u i) * φ (r b i) = 0 := by
      have h' := congrArg e (hx b)
      rw [dotProduct,map_sum,map_zero] at h'
      refine Eq.trans (Finset.sum_congr rfl ?_) h'
      exact fun _ _ => by rw [map_mul,hs,he,mul_comm]
    funext i
    apply Subtype.ext
    exact (hu i).symm.trans (h u hh i)
  obtain ⟨z,hz⟩ := nonsingular_rows s hi
  have hj : Function.Injective e := Subtype.val_injective
  have he := (map_eq_zero_iff e hj).not.mpr hz
  rw [RingHom.map_det] at he
  exact ⟨z,he⟩

variable {T : Observation ι α} {F : ι → Formal ι} {v : β → Formal ι} {a : Arc ι}

noncomputable def matrix (T : Observation ι α) (a : Arc ι) (z : ι → α) : Matrix ι ι Series :=
  Matrix.of fun i j => T.lift a (T.shift (z i) j)

theorem full_rank (H : ObservationAlgebra T) (hr : Reads F T.response) (ht : Includes T)
    (ha : IsLocalHom a) (hf : ∀ i, a (F i) = 0) (hv : ∀ j, Conv (v j))
    (hc : ∀ j, Conv (a (v j))) (hi : Isolated F v a) :
    ∃ z : ι → α, (∀ i, Conv (T.lift a (z i))) ∧ (matrix T a z).det ≠ 0 := by
  obtain ⟨φ,hφ⟩ := lift_hom H a
  let γ := {z : α // Conv (T.lift a z)}
  let r (b : γ) (i : ι) := T.shift b.val i
  have h (u : ι → α) (hu : ∀ b, ∑ i, φ (u i) * φ (r b i) = 0) (i) : φ (u i) = 0 := by
    rw [hφ]
    apply trivial_kernel H hr ht ha hf hv hc hi u _ i
    intro z hz
    simpa only [r,hφ] using hu ⟨z,hz⟩
  obtain ⟨z,hz⟩ := independent_image φ r h
  refine ⟨fun i => (z i).val,fun i => (z i).property,?_⟩
  simpa only [matrix,r,hφ] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

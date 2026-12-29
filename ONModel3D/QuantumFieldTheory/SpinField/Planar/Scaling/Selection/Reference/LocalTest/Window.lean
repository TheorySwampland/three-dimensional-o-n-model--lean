module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The finite word table acts by orthogonal projection under the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}

/-- The closed span of a single finite letter table. -/
abbrev window (q : Letters A) (S : Finset Site) : Submodule ℝ (Hilbert q) :=
  (span ℝ (Set.range ((Hilbert.tests q).word S))).topologicalClosure

theorem window_mono (h : S ⊆ T) : window q S ≤ window q T := by
  apply topologicalClosure_mono
  refine span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  rw [(Hilbert.tests q).split S T h x]
  exact sum_mem fun y _ => subset_span (Set.mem_range_self _)

theorem window_word (S : Finset Site) (x : ↥S → A) : (Hilbert.tests q).word S x ∈ window q S :=
  le_topologicalClosure _ (subset_span (Set.mem_range_self x))

theorem orthogonal_window (q : Letters A) (S : Finset Site) (f : Hilbert q) :
    f ∈ (window q S)ᗮ ↔ ∀ x, ⟪(Hilbert.tests q).word S x,f⟫ = 0 := by
  refine ⟨fun h x => h _ (window_word S x),fun h => ?_⟩
  rw [window,orthogonal_closure]
  intro g hg
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    exact h x
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left,hu,hv,zero_add]
  | smul c u _ hu => rw [real_inner_smul_left,hu,mul_zero]

open Meet.Reading.Orbit (source)

variable [Nonempty A] {b : ℕ} {K : Channel b A} (hk : K.push q = q)

theorem window_apply (S : Finset Site) (f : Hilbert q) :
    (window q S).starProjection f = (source hk).localize S f := by
  rw [Sample.localize_apply]
  refine eq_starProjection_of_mem_orthogonal ?_ ((orthogonal_window q S _).mpr ?_)
  · rw [Sample.projection,Tests.expand]
    exact sum_mem fun x _ => (window q S).smul_mem _ (window_word S x)
  intro x
  have h := (source hk).average_residual S f x
  change (entries q S x)⁻¹ * ⟪(Hilbert.tests q).word S x,f - (source hk).projection S f⟫ = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ((source hk).positive S x).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

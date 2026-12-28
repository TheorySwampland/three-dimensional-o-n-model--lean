module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Stationary single-site expectation as orthogonal projection away from the missing letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}

/-- Functions invisible to every finite word off site i. -/
def residual (q : Letters A) (i : Site) : Submodule ℝ (Hilbert q) where
  carrier := { f | ∀ S : Finset Site, i ∉ S → ∀ x, ⟪(Hilbert.tests q).word S x,f⟫ = 0 }
  zero_mem' := fun _ _ _ => inner_zero_right _
  add_mem' := by
    intro f g hf hg S h x
    rw [inner_add_right,hf S h x,hg S h x,zero_add]
  smul_mem' := by
    intro c f hf S h x
    rw [real_inner_smul_right,hf S h x,mul_zero]

def condition (q : Letters A) (i : Site) : Hilbert q →L[ℝ] Hilbert q :=
  (residual q i)ᗮ.starProjection

theorem condition_le (i : Site) (f : Hilbert q) : ‖condition q i f‖ ≤ ‖f‖ :=
  (residual q i)ᗮ.norm_starProjection_apply_le _

theorem condition_twice (i : Site) (f : Hilbert q) :
    condition q i (condition q i f) = condition q i f :=
  starProjection_eq_self_iff.mpr ((residual q i)ᗮ.starProjection_apply_mem _)

theorem condition_word (h : i ∉ S) (x : ↥S → A) :
    condition q i ((Hilbert.tests q).word S x) = (Hilbert.tests q).word S x := by
  refine starProjection_eq_self_iff.mpr ?_
  intro f hf
  exact inner_eq_zero_symm.mpr (hf S h x)

theorem condition_inner (h : i ∉ S) (x : ↥S → A) (f : Hilbert q) :
    ⟪(Hilbert.tests q).word S x,condition q i f⟫ = ⟪(Hilbert.tests q).word S x,f⟫ := by
  exact ((residual q i)ᗮ.inner_starProjection_left_eq_right _ f).symm.trans
    (congrArg (fun g : Hilbert q => ⟪g,f⟫) (condition_word h x))

theorem condition_eq {f g : Hilbert q}
    (h : ∀ S : Finset Site, i ∉ S → ∀ x,
      ⟪(Hilbert.tests q).word S x,f⟫ = ⟪(Hilbert.tests q).word S x,g⟫) :
    condition q i f = condition q i g := by
  have hh : f - g ∈ residual q i := by
    intro S hi x
    rw [inner_sub_right,h S hi x,sub_self]
  rw [← sub_eq_zero,← map_sub]
  exact ((residual q i)ᗮ.starProjection_apply_eq_zero_iff).mpr (le_orthogonal_orthogonal _ hh)

theorem condition_expand (h : i ∉ S) (a : (↥S → A) → ℝ) :
    condition q i ((Hilbert.tests q).expand S a) = (Hilbert.tests q).expand S a := by
  simp only [Tests.expand,map_sum,map_smul,condition_word h]

theorem condition_one (i : Site) : condition q i (Hilbert.tests q).one = (Hilbert.tests q).one := by
  have he : ∑ x, (Hilbert.tests q).word ∅ x = (Hilbert.tests q).one := by
    simpa only [cut_one] using partition ∅ (Hilbert.tests q).one
  rw [← he,map_sum]
  exact sum_congr rfl fun x _ => condition_word (notMem_empty i) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end

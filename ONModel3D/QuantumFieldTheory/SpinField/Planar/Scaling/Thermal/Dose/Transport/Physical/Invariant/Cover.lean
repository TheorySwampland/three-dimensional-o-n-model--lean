module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Small
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover

/-! Once the small orbit contains all larger local vacuum vectors, it also
contains the orbit of every locally generated algebra in the common commutant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (StandardAt)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Complex Filter
open scoped Topology InnerProductSpace Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open UniqueCFT.Entropy.PulseWord.Algebra (meet)

variable {M : ℝ → VonNeumannAlgebra E} {D A : VonNeumannAlgebra E} {Ω : E}
    (hm : ∀ r s, 0 < r → r ≤ s → M r ≤ M s)
    (ha : ∀ r, 0 < r → ∀ X ∈ M r, X ∈ A → X Ω ∈ small M A Ω)

include hm ha

private theorem preserves {r : ℝ} (hr : 0 < r) {X : E →L[ℂ] E}
    (hx : X ∈ M r) (hx' : X ∈ A) :
    ∀ z ∈ small M A Ω, X z ∈ small M A Ω := by
  refine of_cells ?_
  rintro _ ⟨s,hs,Y,hy,hy',rfl⟩
  exact ha (max r s) (hr.trans_le (le_max_left _ _)) (X * Y)
    (mul_mem (hm _ _ hr (le_max_left _ _) hx) (hm _ _ hs.1 (le_max_right _ _) hy))
    (mul_mem hx' hy')

theorem cover (hd : D ≤ A) (hgen : ∀ Q : E →L[ℂ] E,
    (∀ r, 0 < r → ∀ X ∈ M r, X ∈ D → Commute Q X) → Q ∈ D.commutant) :
    closure (Set.range fun X : D => X.val Ω) ⊆ ((orbit (meet (M 1) A) Ω).topologicalClosure : Set E) := by
  let L := small M A Ω
  have hl : IsClosed (L : Set E) := isClosed_closure
  let : CompleteSpace L := hl.completeSpace_coe
  have hp : L.starProjection ∈ D.commutant := by
    refine hgen _ fun r hr X hx hx' => ?_
    exact projection_commute (preserves hm ha hr hx (hd hx'))
      (preserves hm ha hr (star_mem hx) (hd (star_mem hx')))
  have hΩ : L.starProjection Ω = Ω :=
    Submodule.starProjection_eq_self_iff.mpr (ha 1 one_pos 1 (one_mem _) (one_mem _))
  refine Set.Subset.trans (closure_minimal ?_ hl) (small_le hm)
  rintro _ ⟨X,rfl⟩
  refine Submodule.starProjection_eq_self_iff.mp ?_
  rw [← mul_apply_eq_comp,← VonNeumannAlgebra.mem_commutant_iff.mp hp X.val X.property,
    mul_apply_eq_comp,hΩ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Support

/-! Nesting the coupled representation and its vacuum supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B A' B' : VonNeumannAlgebra H}

theorem coupled_le (h : Apart A B) (h' : Apart A' B') (ha : A ≤ A') (hb : B ≤ B') :
    coupled h ≤ coupled h' := by
  have hc : (coupled h').commutant ≤ (coupled h).commutant := by
    intro X hX
    exact mem_dual h fun _ hm _ hn =>
      VonNeumannAlgebra.mem_commutant_iff.mp hX _ (mem_coupled h' (ha hm) (hb hn))
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti hc

theorem projection_cut (h : A ≤ B) (u : H) :
    projection B u * (1 - projection A u) = 0 := by
  have hm : (orbit B.commutant u).toSubmodule ≤ (orbit A.commutant u).toSubmodule := by
    intro z hz
    refine closure_minimal ?_ (orbit A.commutant u).isClosed hz
    rintro _ ⟨x,rfl⟩
    exact orbit_mem _ _ (anti h x.property)
  rw [mul_sub,mul_one,sub_eq_zero]
  exact (Submodule.starProjection_comp_starProjection_of_le hm).symm

theorem separated_zero {v : H} (hc : Cyclic A.commutant v)
    {Z : H →L[ℂ] H} (hZ : Z ∈ A) (hz : Z v = 0) : Z = 0 := by
  refine hc.ext ?_ (zero_mem _) ?_
  · rwa [VonNeumannAlgebra.commutant_commutant]
  intro X _
  rw [hz,zero_apply]

theorem projection_nonzero {u v : H} (hc : Cyclic A.commutant v) (hu : u ≠ 0) :
    projection A u v ≠ 0 := by
  intro he
  have h := projection_fixed A u (home A u)
  rw [separated_zero hc (projection_mem A u) he,zero_apply] at h
  exact hu h.symm

theorem cyclic_of_projection {u : H} (hp : 1 - projection A u = 0) : Cyclic A.commutant u := by
  intro z
  change z ∈ (orbit A.commutant u).toSubmodule
  apply Submodule.starProjection_eq_self_iff.mp
  change projection A u z = z
  rw [← sub_eq_zero.mp hp,one_apply_eq_self]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

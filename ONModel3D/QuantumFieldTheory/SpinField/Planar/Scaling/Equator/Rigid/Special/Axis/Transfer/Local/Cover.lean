module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak.Pulse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compactly supported real tests transfer the weak commutant identity
from open patches to the region they cover. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection (Inside Pulses Weak field)
open scoped ContDiff InnerProductSpace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D : Set (Point 2)}

theorem weak_of_open_cover (_hr : J.IsRegular)
    (h : ∀ x ∈ D, ∃ U : Set (Point 2), IsOpen U ∧ x ∈ U ∧ Pulses J M U)
    {f : RealTest} (hf : Inside D f) (i : Fin 2) : Weak J M i f := by
  classical
  let I := {U : Set (Point 2) // IsOpen U ∧ Pulses J M U}
  let U (j : I) := j.val
  have hcover : tsupport ⇑f ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨V, hV, hxV, hp⟩ := h x (hf.2 hx)
    exact Set.mem_iUnion.mpr ⟨⟨V, hV, hp⟩, hxV⟩
  obtain ⟨s, hs⟩ := hf.1.isCompact.elim_finite_subcover U (fun j => j.property.1) hcover
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    (isClosed_tsupport ⇑f) (fun j : s => U j.val) (fun j => j.val.property.1) fun x hx => by
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  let g (j : s) : RealTest := (hf.1.smul_left (f := ⇑(φ j))).toSchwartzMap
    ((φ j).contMDiff.contDiff.smul (f.smooth ⊤))
  have hg (j : s) : Inside (U j.val) (g j) :=
    ⟨hf.1.smul_left (f := ⇑(φ j)), (tsupport_smul_subset_left (φ j) f).trans (hφ j)⟩
  have hsum : ∑ j, g j = f := by
    apply SchwartzMap.ext
    intro x
    have he (j : s) : g j x = φ j x • f x := rfl
    simp only [sum_apply, he, ← Finset.sum_smul]
    by_cases hx : f x = 0
    · rw [hx, smul_zero]
    have hone := φ.sum_eq_one (subset_tsupport _ hx)
    rw [finsum_eq_sum_of_fintype] at hone
    rw [hone, one_smul]
  intro B hB u v
  rw [← hsum]
  simp only [field, map_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  exact (j.val.property.2.weak i (hg j)) B hB u v

theorem pulses_of_open_cover (hr : J.IsRegular)
    (h : ∀ x ∈ D, ∃ U : Set (Point 2), IsOpen U ∧ x ∈ U ∧ Pulses J M U) :
    Pulses J M D :=
  Pulses.of_weak hr fun i _ hf => weak_of_open_cover hr h hf i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end

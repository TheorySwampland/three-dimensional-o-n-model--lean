module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Weak.Capture
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak

open Filter
open scoped RealInnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : E →ₗᵢ[ℝ] H) (U : Ultrafilter ℕ) (Q : ℕ → Submodule ℝ H)

variable {ι : Type*} (B A : ι → ℕ → Submodule ℝ H)
    [∀ j i, (B j i).HasOrthogonalProjection] [∀ j i, (A j i).HasOrthogonalProjection]

theorem contract (D : Submodule ℝ H) [D.HasOrthogonalProjection] (x y : H) :
    dist (D.starProjection x) (D.starProjection y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact D.norm_starProjection_apply_le _

/-- Test vectors may depend on the requested accuracy, but the index
of the retained record is fixed before taking the lattice limit. -/
theorem test (x : E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (z : ℕ → H) (j : ι),
      ∀ᶠ i in U, dist (J x) (z i) ≤ ε ∧
        dist ((A j i).starProjection (z i)) ((B j i).starProjection (z i)) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in U,
      dist ((A j i).starProjection (J x)) ((B j i).starProjection (J x)) ≤ ε := by
  intro ε hε
  obtain ⟨z,j,hz⟩ := h (ε/3) (by linarith)
  refine ⟨j,?_⟩
  filter_upwards [hz] with i hi
  have ha := (contract (A j i) (J x) (z i)).trans hi.1
  have hb := (contract (B j i) (J x) (z i)).trans hi.1
  rw [dist_comm] at hb
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ha hi.2) hb).trans
    (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! # Comparing the smooth collision mask to a sharp lattice separation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C δ ε : ℝ}
    {k A d r n : ℕ}

def gap (n : ℕ) : ℝ := (2 * (2:ℝ)^n)⁻¹

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

theorem apart_mask {v : Config 2 k} (h : pairMask k n v ≠ 0)
    {i j : Fin k} (hij : i < j) :
    gap n ≤ dist (v i) (v j) := by
  have hsep := pairMask_separation (subset_tsupport _ h) i j hij
  have ht : 1 ≤ (2:ℝ)^n * radius (v i - v j) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    rw [one_pow, mul_pow]
    exact hsep
  rw [gap, inv_le_iff_one_le_mul₀ (by positivity), dist_eq_norm]
  exact ht.trans ((mul_le_mul_of_nonneg_left
    (Collision.Ring.radius_le_two_norm _) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (by ring))

theorem mask_zero (hr : 0 < r) (hδ : δ ≤ gap n) {x : Fin k → Site}
    (hx : ∃ i j, i ≠ j ∧ dist (x i) (x j) < δ * r) :
    pairMask k n (position (mesh r) ∘ x) = 0 := by
  obtain ⟨i,j,hij,he⟩ := hx
  by_contra hm
  have hb : gap n ≤ dist (position (mesh r) (x i)) (position (mesh r) (x j)) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact apart_mask hm h
    · rw [dist_comm]
      exact apart_mask hm h
  have hu := hb.trans (dist_position_le _ _ _)
  rw [mesh_val hr, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hr)] at hu
  exact he.not_ge ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hu)

theorem site_bound (hr : 0 < r) {x : Site} (hx : x ∈ box (A*r)) :
    ‖position (mesh r) x‖ ≤ (A:ℝ) := by
  rw [show ‖position (mesh r) x‖ = (mesh r).val * ‖x‖ from norm_sample_site _ x,
    mesh_val hr, ← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hr)]
  simpa only [Nat.cast_mul] using Critical.mem_box_norm.mp hx

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Delayed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.OffAxis
import UniqueCFT.Field.TwoPointGeometry

/-! # The radial covariance profile

Rotate the displacement itself, keeping the sharp bound on the
coordinate ray. The axis value at zero plays no role in the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {G : Point 2 → ℝ}

def profile (G : Point 2 → ℝ) (r : ℝ) := G (r • Rotation.axis 0)

theorem norm_ray {r : ℝ} (hr : 0 < r) : ‖r • Rotation.axis 0‖ = r := by
  simp [Rotation.axis, norm_smul, Pi.norm_single, Real.norm_of_nonneg hr.le]

theorem Regular.orthogonal (h : Regular μ b G)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (ho : Q.transpose * Q = 1) (x : Point 2) :
    G (Q.mulVec x) = G x := by
  have hd : Q.det ^ 2 = 1 := by
    simpa only [sq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det ho
  rcases sq_eq_one_iff.mp hd with hQ | hQ
  · exact h.invariant Q ho hQ x
  have hn := h.invariant (-Q) (by simp [ho]) (by norm_num [Matrix.det_neg, hQ]) x
  rwa [Matrix.neg_mulVec, h.even] at hn

theorem Regular.on_ray (h : Regular μ b G) (x : Point 2) :
    profile G (Interaction.radius x) = G x := by
  let y := radius x • Rotation.axis 0
  have he : radius y = radius x := by
    have hr : 0 ≤ radius x := Real.sqrt_nonneg _
    unfold y
    rw [Geometry.radius_smul hr]
    norm_num [Rotation.axis, radius, Pi.single_apply, Fin.sum_univ_succ]
  obtain ⟨Q, hQ, hrot⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq x y
    (by rw [← Geometry.radius_sq, ← Geometry.radius_sq, he])
  change G y = _
  rw [← hrot]
  exact h.orthogonal hQ x

theorem Regular.continuous_profile (h : Regular μ b G) :
    ContinuousOn (profile G) (Set.Ioi 0) := by
  intro r hr
  have hx : r • Rotation.axis 0 ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_ray hr]; exact hr)
  have hc : ContinuousAt (fun t : ℝ => t • Rotation.axis 0) r :=
    continuousAt_id.smul continuousAt_const
  exact ((h.continuous _ hx).comp (f := fun t : ℝ => t • Rotation.axis 0) hc).continuousWithinAt

theorem Regular.bound {C : Point 2 → ℝ} {B : ℝ} (h : Regular μ b G)
    (he : C =ᵐ[volume] G) (hb : ∀ᵐ z ∂volume, 0 ≤ C z ∧ ‖C z‖ ≤ B / ‖z‖)
    {x : Point 2} (hx : x ≠ 0) : 0 ≤ G x ∧ G x ≤ B / ‖x‖ := by
  have h₁ : ∀ᵐ z ∂volume, True → 0 ≤ G z :=
    (he.and hb).mono fun _ hz _ => hz.2.1.trans_eq hz.1
  have h₂ : ∀ᵐ z ∂volume, True → G z ≤ B / ‖z‖ := by
    filter_upwards [he,hb] with z hz h' _
    rw [← hz]
    exact (Real.le_norm_self _).trans h'.2
  exact ⟨Critical.le_of_ae_at continuousAt_const (h.continuous x hx)
    (Eventually.of_forall fun _ => trivial) h₁,
    Critical.le_of_ae_at (h.continuous x hx)
      (continuousAt_const.div continuousAt_id.norm (norm_ne_zero_iff.mpr hx))
      (Eventually.of_forall fun _ => trivial) h₂⟩

theorem radial {P : FieldLaw 1} {C : Point 2 → ℝ} {B : ℝ}
    (h : Regular P unit G) (he : C =ᵐ[volume] G) (hB : 0 ≤ B)
    (hb : ∀ᵐ z ∂volume, 0 ≤ C z ∧ ‖C z‖ ≤ B / ‖z‖) :
    Radial P (profile G) B := by
  refine ⟨hB, h.continuous_profile, ?_, ?_⟩
  · intro r hr
    have hx : r • Rotation.axis 0 ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_ray hr]; exact hr)
    have hc := h.bound he hb hx
    rw [norm_ray hr] at hc
    exact hc
  · intro f g hf hg
    simp only [h.on_ray]
    exact h.represents f g hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end

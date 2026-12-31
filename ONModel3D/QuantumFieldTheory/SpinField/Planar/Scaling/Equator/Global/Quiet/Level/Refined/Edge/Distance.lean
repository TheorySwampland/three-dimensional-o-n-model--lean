module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiplying by the distance between endpoints makes the radial error estimate uniform in their spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

variable {p q w z : ℂ}

theorem ray_distance (hp : ‖p‖ = 1) (hz : z ≠ p) (hw : w ≠ p) :
    dist (ray p z) (ray p w) = dist z w / (dist p z * dist p w) := by
  have hn {x : ℂ} (hx : x ≠ p) : conj (x-p) ≠ 0 := by
    simpa only [ne_eq,map_eq_zero] using sub_ne_zero.mpr hx
  rw [ray,ray,Complex.dist_eq,← mul_sub,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    Complex.norm_conj,hp,one_mul,one_mul,← Complex.dist_eq,Corner.flip,Corner.flip,
    dist_inv_inv₀ (hn hz) (hn hw),Complex.dist_conj_conj,Complex.norm_conj,
    Complex.norm_conj,dist_sub_right,← Complex.dist_eq,← Complex.dist_eq,dist_comm z p,dist_comm w p]

theorem develop_distance (hp : ‖p‖ = 1) (q : ℂ) (hz : z ≠ p) (hw : w ≠ p) :
    dist (develop p q z) (develop p q w) =
      dist p q * (dist z w / (dist p z * dist p w)) := by
  rw [develop,develop,dist_smul₀,Real.norm_of_nonneg dist_nonneg,dist_sub_right,
    ray_distance hp hz hw]

theorem develop_norm (hp : ‖p‖ = 1) (hne : p ≠ q) (hz : z ≠ p) :
    ‖develop p q z‖ = dist q z / dist p z := by
  have he : develop p q q = 0 := by simp [develop]
  have hn := dist_pos.mpr hne
  have hm := dist_pos.mpr hz.symm
  rw [← dist_zero_right,← he,develop_distance hp q hz hne.symm,dist_comm z q]
  field_simp

theorem radial_distance (hz : z ≠ 0) : dist z (‖z‖⁻¹ • z) = |‖z‖-1| := by
  rw [dist_eq_norm,show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs]
  have hp := norm_pos_iff.mpr hz
  have he := abs_mul (1-‖z‖⁻¹) ‖z‖
  rw [abs_of_nonneg (norm_nonneg z),sub_mul,one_mul,inv_mul_cancel₀ hp.ne'] at he
  exact he.symm

theorem ratio_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (hp : ‖p‖ = 1) (hne : p ≠ q) (hz : z ≠ p)
    (he : dist z w ≤ u*min (dist p z) (dist q z)) :
    w ≠ p ∧ dist (develop p q z) (develop p q w) ≤ 4*u*‖develop p q z‖ := by
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hu)
  have h₂ := he.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hu)
  have hd : dist p z ≤ 2*dist p w := by
    have hm := mul_le_mul_of_nonneg_right hu' (dist_nonneg (x := p) (y := z))
    linarith only [h₁,hm,dist_triangle p w z,dist_comm z w]
  have hw : w ≠ p := fun h => (dist_pos.mpr hz.symm).not_ge (by simpa [h] using hd)
  refine ⟨hw,?_⟩
  have hpz := dist_pos.mpr hz.symm
  have hpw := dist_pos.mpr hw.symm
  rw [develop_distance hp q hz hw,develop_norm hp hne hz]
  field_simp
  have ht := mul_le_mul_of_nonneg_right (dist_triangle p z q) (dist_nonneg (x := z) (y := w))
  rw [dist_comm z q] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left h₂ hpz.le,
    mul_le_mul_of_nonneg_left h₁ (dist_nonneg (x := q) (y := z)),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hu (dist_nonneg (x := q) (y := z)))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end

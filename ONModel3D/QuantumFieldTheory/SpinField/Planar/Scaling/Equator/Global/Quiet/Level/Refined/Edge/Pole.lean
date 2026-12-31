module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The opening and the remote test both miss the inversion pole, even though the rear arc has no imposed clearance. -/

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

theorem pole_missed {A : Set ℂ} (hp : ‖p‖ = 1) (hC : 0 ≤ C*h) (hs : C*h < 1)
    (ho : IsOpen A) (he : A \ ball 0 1 ⊆ wing p q C h) : p ∉ A := by
  intro hz
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝[>] 1) (𝓝 p) := by
    have ht := (show Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).smul
      (tendsto_const_nhds (x := p))
    rwa [one_smul] at ht
  obtain ⟨s,h₁,h₂⟩ := ((ht.eventually (ho.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have hpos : (1:ℝ) < s := h₂
  have hn : ‖s • p‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hpos.le),hp,mul_one]
  have hd : dist p (s • p) = s-1 := by
    rw [dist_comm,dist_eq_norm,show s • p - p = (s-1) • p by rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hpos.le),hp,mul_one]
  have hh : |‖s • p‖-1| ≤ C*h*dist p (s • p) :=
    (he ⟨h₁,by rw [mem_ball_zero_iff,hn]; exact hpos.not_gt⟩).trans
      (mul_le_mul_of_nonneg_left (min_le_left ..) hC)
  rw [hd,hn,abs_of_pos (sub_pos.mpr hpos)] at hh
  exact (mul_lt_of_lt_one_left (sub_pos.mpr hpos) hs).not_ge hh

def spin (p : ℂ) (hp : ‖p‖ = 1) : Circle :=
  ⟨p*I,by
    change p*I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_mul,hp,Complex.norm_I,one_mul]⟩

def offset (p z : ℂ) := z + p

def unroll (p q : ℂ) (hp : ‖p‖ = 1) :=
  shift (spin p hp) (dist p q)⁻¹ (Corner.flip (q-p))

theorem unroll_eq (hp : ‖p‖ = 1) (hne : p ≠ q) (z : ℂ) :
    develop p q (offset p (Corner.flip (unroll p q hp z))) = z := by
  have hc : (-I*conj p) * (p*I) = 1 := by
    rw [show (-I*conj p)*(p*I) = -(I*I)*(p*conj p) by ring,
      Complex.I_mul_I,Complex.mul_conj,← Complex.sq_norm,hp,one_pow]
    simp
  rw [develop,offset,ray,ray,add_sub_cancel_right,flip_twice,← mul_sub,
    unroll,shift,add_sub_cancel_right,mul_smul_comm,smul_inv_smul₀ (dist_pos.mpr hne).ne',
    rotation_apply]
  change -I*conj p*(p*I*z) = z
  rw [← mul_assoc,hc,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end

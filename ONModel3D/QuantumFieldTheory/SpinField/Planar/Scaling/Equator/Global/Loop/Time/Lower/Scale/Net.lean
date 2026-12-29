module

public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Entropy.Contact.Arm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure lengths in the units of one good physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Metric
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {s r a b : ℝ}

/-- Read the same net in units of the physical radius. No dilation
symmetry of the net is assumed. -/
def units (N : Net H) (s : ℝ) : Net H where
  alg W := N.alg ((fun p : Point => exp s • p) '' W)
  mono := fun _ _ h => N.mono (image_mono h)
  generate W A ho h := by
    apply N.generate _ _ (isOpenMap_smul₀ (exp_pos s).ne' W ho)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨T,ht,hi,ha⟩ := h p hp
    exact ⟨_,isOpenMap_smul₀ (exp_pos s).ne' T ht,mem_image_of_mem _ hi,ha⟩

private theorem shadow_scale (s : ℝ) (p : Point) (z : ℂ) :
    position (exp s • p) + time (exp s • p) • z =
      exp s • (position p + time p • z) := by
  have h₁ : position (exp s • p) = exp s • position p := by
    apply Complex.ext
    · simp only [position,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,Complex.smul_re]
    · simp only [position,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,Complex.smul_im]
      ring
  have h₂ : time (exp s • p) = exp s * time p := by
    simp [time]
    ring
  rw [h₁,h₂,mul_smul,smul_add]

theorem plane (s : ℝ) (N : Net H) {A B : Set ℂ}
    (ha : IsOpen A) (hb : IsOpen B) (h : ∀ z : ℂ, exp s • z ∈ B ↔ z ∈ A) :
    planeNet (units N s) A = planeNet N B := by
  have he : (fun p : Point => exp s • p) '' develop A = develop B := by
    have hi (p : Point) : exp s • p ∈ develop B ↔ p ∈ develop A := by
      rw [mem_develop,mem_develop]
      exact forall_congr' fun z => forall_congr' fun _ => by rw [shadow_scale,h]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p,hp,rfl⟩
      exact (hi p).mpr hp
    · intro p hp
      have ht : exp s • ((exp s)⁻¹ • p) = p := smul_inv_smul₀ (exp_pos s).ne' p
      exact ⟨_, (hi _).mp (ht.symm ▸ hp), ht⟩
  rw [planeNet_open _ ha, planeNet_open _ hb]
  exact congrArg N.alg he

theorem disk (s : ℝ) (N : Net H) :
    planeNet (units N s) (ball 0 1) = planeNet N (ball 0 (exp s)) := by
  refine plane s N isOpen_ball isOpen_ball ?_
  intro z
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    mem_ball,dist_zero_right]
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ (exp_pos s)).mp
    rwa [mul_one]
  · exact mul_lt_of_lt_one_right (exp_pos s)

theorem wing (s a b : ℝ) (N : Net H) :
    planeNet (units N s) (Sweep.openWing 1 a b) =
      planeNet N (Sweep.openWing (exp s) (exp s*a) (exp s*b)) := by
  refine plane s N ((Sweep.isOpen_tube _ _ _).sdiff isClosed_closedBall)
    ((Sweep.isOpen_tube _ _ _).sdiff isClosed_closedBall) ?_
  intro z
  have ht := Sweep.scale_tube (r := 1) (a := a) (b := b) (z := z) (exp_pos s)
  rw [mul_one] at ht
  have hn : exp s * ‖z‖ ≤ exp s * 1 ↔ ‖z‖ ≤ 1 := mul_le_mul_iff_right₀ (exp_pos s)
  rw [mul_one] at hn
  simp only [Sweep.openWing,Set.mem_sdiff,ht,mem_closedBall,dist_zero_right,
    norm_smul,Real.norm_of_nonneg (exp_pos _).le,hn]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

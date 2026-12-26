module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Transfer

/-! Recover the mass of the octave from the auxiliary angular test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}
open Response (volume form near far J tailSq shell cost)
open Annulus (width)
open Parameter (δ)

variable {A : ℝ}

variable {P : Trial N β s n a L}

theorem lower (he : Error P C) (hC : 0 ≤ C) :
    (Parameter.v s)^2 * (volume L * (width s)^2 * shell a P.K) ≤
      64 * ((Parameter.v s)^2 * form P.b P.φ P.T + C * volume L * goal s a) := by
  have hv := (Response.volume_pos L).le
  have hs := zero_le_one.trans P.scale.one_le
  have hw := P.scale.width_pos
  have hwa : width s ≤ (a:ℝ) := by linarith only [P.lower,hw]
  let _ := P.nz
  have hl : volume L * (width s)^2 * shell a P.K ≤ 32 * form P.b P.φ P.graph.K :=
    Response.band_lower P.period hw.le hwa P.scale.ε_pos.le P.shift P.K_nonneg
  have hi := Response.form_compare P.nonneg P.T_nonneg (Probe.K_nonneg P.graph) P.range
  have ht := hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he.root (by positivity)))
  have hc := mul_le_mul_of_nonneg_left (P.scale.loss a P.lower P.upper)
    (show 0 ≤ C * volume L * s * (Parameter.v s)^2 * (width s)^2 by positivity)
  have h := mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left ht (by norm_num))) (sq_nonneg (Parameter.v s))
  unfold goal
  linarith only [h,hc]

theorem shell_of_form (he : Error P C) (hC : 0 ≤ C)
    (hu : (Parameter.v s)^2 * form P.b P.φ P.T ≤ B * volume L * goal s a) :
    shell a P.K ≤ (64*(B+C))*s*(width s/(a:ℝ))^4 := by
  have hp := P.scale.v_pos
  have hw := P.scale.width_pos
  have hv := Response.volume_pos L
  apply le_of_mul_le_mul_left _ (show 0 < (Parameter.v s)^2 * volume L * (width s)^2 by positivity)
  have hl := lower he hC
  unfold goal at hu hl
  linarith only [hu,hl]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end

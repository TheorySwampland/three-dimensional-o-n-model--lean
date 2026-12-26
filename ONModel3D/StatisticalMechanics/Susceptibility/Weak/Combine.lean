module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Shell
public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Lower
public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Upper

/-! A single periodic ramp controls one octave at a time, uniformly in the box. -/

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

def factor (A B C : ℝ) :=
  B * ((A+2) + (A+2)^2 * (2*A+2*C) + (C*A+C))

theorem finite (hs : Small P A) (he : Error P C) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hg : Response.Good N β B) :
    (Parameter.v s)^2 * form P.b P.φ P.T ≤ factor A B C * volume L * goal s a := by
  have hv := (Response.volume_pos L).le
  have ht := upper hA hs hg
  have hn := near_le hs he hC.le
  have hf := far_le hs he hC.le hA.le
  have hs' := zero_le_one.trans P.scale.one_le
  have h1 := mul_le_mul_of_nonneg_right P.scale.time_le (show 0 ≤
    volume L * ((A+2) * (Parameter.v s)^2 * s * (width s/(a:ℝ))^4) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hn
    (sq_nonneg ((A+2) * Parameter.v s * s * (width s/(a:ℝ))^2))
  have hw := congrArg (fun z : ℝ => (A+2)^2 * (Parameter.v s)^2 * (2*A+2*C) *
    volume L * (width s/(a:ℝ))^4 * z) P.scale.width_eq
  refine ht.trans ?_
  rw [factor, mul_assoc B, mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB.le
  unfold goal at hf ⊢
  linarith only [h1,h2,hf,hw]

theorem shell_bound (hB : 0 < B) (hg : Response.Good N β B)
    (hC : 0 < C) (hc : Probe.Estimate N β C) : Shell N β := by
  intro A hA
  refine ⟨64*(factor A B C+C), by unfold factor; positivity, ?_⟩
  intro s n a L P hs
  have he := error_of_probe hs hc
  exact shell_of_form he hC.le (finite hs he hA hB hC hg)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end

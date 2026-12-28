module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Tail

/-! A strictly positive private output channel loses norm on
every nonconstant square-integrable input when its output mixes.
No common strict contraction factor is asserted here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Reading Reference
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q p : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (hk : K.push q = p) {C : ℝ} {f : E}

theorem tail (h : ‖Reverse.posterior Q hk f‖ = ‖Q.embed f‖) :
    Tail (Reverse.posterior Q hk f) := by
  let r := K.rule (fun _ => Classical.arbitrary A)
  intro D
  exact ⟨fun j => exterior Q r K (cubes.box j) (box D) f,
    fun _ => outside _ _ _,exterior_limit Q hk r _ f h⟩

theorem strict (hm : Mixing.Bound p C) (hz : Q.law f = 0) (hne : Q.embed f ≠ 0) :
    ‖Reverse.posterior Q hk f‖ < ‖Q.embed f‖ := by
  refine (Reverse.norm Q hk f).lt_of_ne fun he => hne (norm_eq_zero.mp ?_)
  have h := (tail Q hk he).zero (Reverse.positive hk) hm
    ((Reverse.expectation Q hk f).trans hz)
  rw [← he,h,norm_zero]

def gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : E →L[ℝ] H) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E H ℝ).flip L).comp ((innerSL ℝ).comp L)

/-- The two-test posterior covariance of the full lattice. -/
def response : E →L[ℝ] E →L[ℝ] ℝ :=
  gram Q.embed - gram (Reverse.posterior Q hk)

theorem response_apply (f g : E) :
    response Q hk f g =
      ⟪Q.embed f,Q.embed g⟫ - ⟪Reverse.posterior Q hk f,Reverse.posterior Q hk g⟫ := rfl

theorem response_one (f : E) : response Q hk f B.one = 0 := by
  rw [response_apply,Q.one,Reverse.constant,real_inner_comm,real_inner_comm (Hilbert.tests p).one]
  exact sub_eq_zero.mpr (Reverse.expectation Q hk f).symm

theorem response_symm (f g : E) : response Q hk f g = response Q hk g f := by
  rw [response_apply,response_apply,real_inner_comm (Q.embed f),
    real_inner_comm (Reverse.posterior Q hk f)]

theorem response_diag (f : E) :
    response Q hk f f = ‖Q.embed f‖^2 - ‖Reverse.posterior Q hk f‖^2 := by
  rw [response_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem response_pos (hm : Mixing.Bound p C)
    (hne : Q.embed f ≠ Q.law f • (Hilbert.tests q).one) :
    0 < response Q hk f f := by
  let g := f - Q.law f • B.one
  have hg : Q.law g = 0 := by
    unfold g
    rw [map_sub,map_smul,Q.law_one,smul_eq_mul,mul_one,sub_self]
  have he : Q.embed g ≠ 0 := by
    unfold g
    rw [map_sub,map_smul,Q.one,sub_ne_zero]
    exact hne
  have hv : 0 < response Q hk g g := by
    rw [response_diag,sub_pos]
    exact pow_lt_pow_left₀ (strict Q hk hm hg he) (norm_nonneg _) (by decide)
  unfold g at hv
  simpa only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,response_one,
    response_symm Q hk B.one,smul_zero,sub_zero] using hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

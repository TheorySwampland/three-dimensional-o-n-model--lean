module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleLimit

/-! The vertical extension of a continuous Hankel curve, formula (9).
The diagonal copy of the Hilbert space is preserved by analytic
uniqueness, so both the curve and the norm identity descend. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open Set

namespace AngleGram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {r : ℝ} {V : ℝ → H}

theorem extension (h : AngleGram r V) :
    ∃ F : ℂ → H, DifferentiableOn ℂ F (strip r) ∧
      (∀ t : ℝ, |t| < r → F t = V t) ∧ ∀ z ∈ strip r, ‖F z‖ = ‖V z.re‖ := by
  obtain ⟨A,hA,hg⟩ := h.generator
  let U := Double.embed ∘ V
  have hc : ContinuousOn U (Ioo (-r) r) :=
    Double.embed.continuous.comp_continuousOn h.continuous
  have he : ∀ a ∈ Ioo (-r) r, (∫ t in (0:ℝ)..a, U t,U a - U 0) ∈ A.graph := by
    intro a ha
    simp only [U,Function.comp_apply,← map_sub,
      Double.embed.intervalIntegral_comp_comm (h.integrable ha)]
    exact hg a ha
  have hd : BandData hA r U :=
    ⟨h.pos,hc,fun m _ ha => bandCurve_real hA hc h.pos he m ha⟩
  let F := Double.read ∘ bandLimit hA U
  have hf : DifferentiableOn ℂ F (strip r) :=
    Double.read.differentiable.comp_differentiableOn hd.differentiable
  have hreal (t : ℝ) (ht : t ∈ Ioo (-r) r) : F t = V t := by
    simp only [F,Function.comp_apply,hd.real ht,U,Double.read_embed]
  have hdiag : EqOn (Double.embed ∘ F) (bandLimit hA U) (strip r) := by
    apply strip_identity h.pos (Double.embed.differentiable.comp_differentiableOn hf)
      hd.differentiable
    intro t ht
    rw [Function.comp_apply,hreal t ht,hd.real ht]
    rfl
  refine ⟨F,hf,fun t ht => hreal t (abs_lt.mp ht),fun z hz => ?_⟩
  rw [← Double.norm_embed (F z),show Double.embed (F z) = _ from hdiag hz,hd.norm hz]
  exact Double.norm_embed _

theorem bounded_extension {w : ℝ} (hw : 0 < w) (h : AngleGram (2*w) V) :
    ∃ (F : ℂ → H) (C : ℝ), 1 ≤ C ∧
      (∀ z : ℂ, |z.re| < w → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ C) ∧
      ∀ t : ℝ, |t| < w → F t = V t := by
  have hs : Icc (-w) w ⊆ Ioo (-(2*w)) (2*w) :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.continuous.mono hs)
  obtain ⟨F,hf,hreal,hnorm⟩ := h.extension
  refine ⟨F,max 1 C,le_max_left _ _,fun z hz => ?_,fun t ht => hreal t (by linarith)⟩
  have hmem := abs_le.mp hz.le
  have hz' : z ∈ strip (2*w) := hs hmem
  exact ⟨hf.differentiableAt ((strip_open _).mem_nhds hz'),
    (hnorm _ hz').trans_le ((hC _ hmem).trans (le_max_right _ _))⟩

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end

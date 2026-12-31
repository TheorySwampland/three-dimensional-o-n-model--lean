module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Power
import UniqueCFT.Analysis.Modular.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both real subspaces have the same polar conjugation. After
reversing the second strip its lower edge matches the upper edge
of the first strip in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Complex Set UniqueCFT.Modular
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H} {h : ℝ} {a b g : ℝ → ℂ} {F : ℂ → ℂ}

def orbit (S : StandardSubspace H) (v x : H) (t : ℝ) := ⟪v,motion S t x⟫_ℂ

theorem traced (v : H) (hh : 0 < h) (he : Reach (fun t => unitary S t) x y h) :
    ∃ F, Trace F h (orbit S v x) (orbit S v y) := by
  obtain ⟨f,hd,hc,⟨C,hC⟩,hl,hr⟩ := he
  let L := innerSL ℂ v
  refine ⟨L ∘ f,hh,L.continuous.comp_continuousOn hc,L.differentiable.comp_differentiableOn hd,
    ⟨‖v‖*C,fun z hz => ?_⟩,fun t => ?_,fun t => ?_⟩
  · exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hC _ hz.1 hz.2) (norm_nonneg _))
  · rw [Function.comp_apply,hl]
    rfl
  rw [Function.comp_apply,hr]
  rfl

theorem reversed (hf : Trace F h a b) :
    ∃ K, Trace K h (fun t => b (-t)) (fun t => a (-t)) := by
  let p (z : ℂ) := -z+h*I
  have hd : Differentiable ℂ p := differentiable_id.neg.add_const _
  have he (z : ℂ) : (p z).im = -z.im+h := by simp [p]
  have hc (z : ℂ) (hz : z.im ∈ Icc 0 h) : (p z).im ∈ Icc 0 h := by
    rw [he]
    constructor <;> linarith only [hz.1,hz.2]
  have hi (z : ℂ) (hz : z.im ∈ Ioo 0 h) : (p z).im ∈ Ioo 0 h := by
    rw [he]
    constructor <;> linarith only [hz.1,hz.2]
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨F ∘ p,hf.pos,hf.cont.comp hd.continuous.continuousOn hc,
    hf.hol.comp hd.differentiableOn hi,⟨C,fun z hz => hC _ (hc _ hz)⟩,fun t => ?_,fun t => ?_⟩
  · rw [← hf.back,ofReal_neg]
    rfl
  rw [← hf.front,ofReal_neg,Function.comp_apply]
  congr 1
  unfold p
  ring

theorem upper (v : H) (hx : x ∈ S.toClosedSubmodule) :
    ∃ F, Trace F π (orbit S v x) (orbit S v (polar S x)) := by
  have h := Graph.fixed hx
  have he := Quarter.along_reach h (le_refl 0) Real.pi_pos (zero_add _).le
  rw [Quarter.along_zero h,zero_add,Quarter.along_top h] at he
  exact traced v Real.pi_pos he

theorem lower (v : H) (hx : x ∈ S.symplComp.toClosedSubmodule) :
    ∃ F, Trace F π (orbit S v (polar S x)) (orbit S v x) := by
  obtain ⟨F,hf⟩ := upper v hx
  simpa only [orbit,polar_complement,motion_complement,neg_neg] using! reversed hf

theorem midway (v : H) (hx : x ∈ S.toClosedSubmodule) :
    ∃ F, Trace F (π/2) (orbit S v x) (orbit S v (Quarter.along S x (π/2))) := by
  have h := Graph.fixed hx
  have ht := half_pos Real.pi_pos
  have he := Quarter.along_reach h (le_refl 0) ht (by linarith only [ht])
  rw [Quarter.along_zero h,zero_add] at he
  exact traced v ht he

theorem of_real {u w : ℕ → H}
    (hu : ∀ j, u j ∈ S.toClosedSubmodule) (hw : ∀ j, w j ∈ S.symplComp.toClosedSubmodule)
    (h₁ : Approximation (fun j => orbit S v (u j)) g)
    (h₂ : Approximation (fun j => orbit S v (w j)) g)
    (h₃ : Approximation (fun j => orbit S v (polar S (u j))) b)
    (h₄ : Approximation (fun j => orbit S v (polar S (w j))) b)
    (h₅ : Approximation (fun j => orbit S v (Quarter.along S (u j) (π/2))) a) :
    RealRow g a :=
  realRow h₁ h₅ h₃ h₂ h₄ (fun j => midway v (hu j))
    (fun j => upper v (hu j)) (fun j => lower v (hw j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Size
public import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Ring

/-! Translation of the wired response is exact. A coefficient
determined at the origin therefore cancels every translated residual
at the prescribed wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics PhaseDiagram
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {A D : Finset Site} {G : Ω → ℝ} {F H : Fin 2 → Ω → ℝ}

def place (x : Site) (a : ℝ) (F : Fin 2 → Ω → ℝ) (j : Fin 2) (σ : Ω) : ℝ :=
  a * F j (shift x σ)

theorem VectorTest.place (h : VectorTest A F) (x : Site) (a : ℝ) :
    VectorTest (move x A) (Match.place x a F) where
  continuous i := continuous_const.mul ((h.continuous i).comp (continuous_shift x))
  support i := by
    intro σ τ he
    have ht : F i (shift x σ) = F i (shift x τ) :=
      h.support i fun y hy => he _ ((mem_move x y).mpr hy)
    simp only [Match.place,ht]
  flip i j σ := by
    change a * F j (rotateConfig (toggle i) (shift x σ)) = _
    rw [h.flip]
    by_cases hi : i = j <;> simp [hi,Match.place]
  swap i j σ := congrArg (a * ·) (h.swap i j (shift x σ))

theorem first_move (x : Site) (β : ℝ) (D : Finset Site) (hg : Continuous G) (j : Fin 2) :
    first β (move x D) (G ∘ shift x) j = first β D G j := by
  have hu (u : Spin 2) :
      wall β (move x D) (G ∘ shift x) (fun _ => u) = wall β D G (fun _ => u) := by
    let f : C(Ω,ℝ) := ⟨G,hg⟩
    let g := f.comp ⟨_,continuous_shift x⟩
    change (∫ σ, g σ ∂(updateLaw β (move x D) (fun _ => u)).toMeasure) =
      ∫ σ, f σ ∂(updateLaw β D (fun _ => u)).toMeasure
    rw [integral_updateLaw,integral_updateLaw]
    exact (resample_shift β x D f (fun _ => u)).symm
  simp only [first,hu]

theorem response_place (x : Site) (a β : ℝ) (D : Finset Site) (hf : Continuous (F 0)) :
    response β (move x D) (place x a F) = a * response β D F := by
  rw [response,response,← first_move x β D hf 0]
  simp only [first,wall,place,Function.comp_apply,integral_const_mul,mul_left_comm _ a]

theorem residual_zero {μ : ProbabilityMeasure Ω} (hμ : ResamplesWindow β A μ) (hA : A ⊆ D)
    (hf : VectorTest A F) (hh : VectorTest A H) (hp : response β D H ≠ 0)
    (x : Site) (a : ℝ) :
    response β (move x D) (place x a (residual F H (ratio β D F H))) = 0 := by
  have hr := hf.sub hh (ratio β D F H)
  rw [response_place x a β D (hr.continuous 0),hf.response_sub hh hμ hA,ratio,
    div_mul_cancel₀ _ hp,sub_self,mul_zero]

variable {μ π : ProbabilityMeasure Ω} {M N : ℝ}

theorem Size.mul (h : Size μ π G M) (a : ℝ) (ha : a^2 * M ≤ N) :
    Size μ π (fun σ => a * G σ) N where
  nonneg := (mul_nonneg (sq_nonneg _) h.nonneg).trans ha
  second := by
    simp only [mul_pow,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.second (sq_nonneg a)).trans ha
  fourth := by
    simp only [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.fourth (by positivity : 0 ≤ a^4)).trans ?_
    exact (show a^4 * M^2 = (a^2*M)^2 by ring).trans_le
      (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h.nonneg) ha 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end

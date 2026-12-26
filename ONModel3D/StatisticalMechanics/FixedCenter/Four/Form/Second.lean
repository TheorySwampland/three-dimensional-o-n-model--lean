module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Smooth
import Mathlib.Tactic.Ring

/-! Expanding the second variation inside a fixed two-path functional. The diagonal
subtraction is precisely the diagonal term in the Hessian of the Gaussian density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open Function Elliptic
open Wick (Lens)

variable {E : Type} [NormedAddCommGroup E] {P : (E → ℝ) → ℝ}

theorem combine (p : Lens P) {u v w z : E → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z)
    (a b c d : ℝ) :
    P (fun y => a * u y + b * v y + c * w y + d * z y) =
      a * P u + b * P v + c * P w + d * P z := by
  have h₁ : Continuous fun y => a * u y + b * v y := (hu.const_mul _).add (hv.const_mul _)
  have h₂ : Continuous fun y => a * u y + b * v y + c * w y := h₁.add (hw.const_mul _)
  rw [p.add h₂ (hz.const_mul _), p.add h₁ (hw.const_mul _), p.add (hu.const_mul _) (hv.const_mul _),
    p.scale _ hu, p.scale _ hv, p.scale _ hw, p.scale _ hz]

variable {T : Type} [Fintype T] [DecidableEq T] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {Y : E → T → ℝ} (S : Finset T)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype T] in
theorem quadratic (g : E → ℝ) (Y : E → T → ℝ) (ξ v d : S → ℝ) (i j : S) (y : E) :
    sample S g Y ξ y *
        (((ξ i - Y y i) * v i - d i) * ((ξ j - Y y j) * v j - d j) -
         if i = j then v i ^ 2 else 0) =
      v i * v j * second S g Y i j ξ y +
      v i * d j * first S g Y i ξ y +
      d i * v j * first S g Y j ξ y +
      d i * d j * sample S g Y ξ y := by
  simp only [sample, first, second, Weak.D_phi, Weak.DD_phi]
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    ring

theorem term_eq (p : Lens P) (hg : Continuous g) (hY : Continuous Y)
    (ψ : (S → ℝ) → ℝ) (ξ : S → ℝ) (i j : S) :
    let v (k : S) := D k ψ ξ
    let d (k : S) := D k (D k ψ) ξ
    Divergence.term (fun x => P (sample S g Y x)) i j ψ ξ =
      P (fun y => sample S g Y ξ y *
        (((ξ i - Y y i) * v i - d i) * ((ξ j - Y y j) * v j - d j) -
         if i = j then v i ^ 2 else 0)) := by
  intro v d
  have hs : Continuous (sample S g Y ξ) :=
    (sample_cont S hg hY).comp (continuous_const.prodMk continuous_id)
  have hf (k : S) : Continuous (first S g Y k ξ) :=
    (first_cont S hg hY k).comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (second S g Y i j ξ) :=
    (second_cont S hg hY i j).comp (continuous_const.prodMk continuous_id)
  have he := combine p ht (hf i) (hf j) hs (v i * v j) (v i * d j) (d i * v j) (d i * d j)
  have hq := funext (quadratic S g Y ξ v d i j)
  rw [hq, he, Divergence.term, DD_sample S p hg hY, D_sample S p hg hY, D_sample S p hg hY]
  dsimp only [v,d]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end

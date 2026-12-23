module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Source

/-! At a negatively marked site the consecutive source readings satisfy one quadratic inequality, for every real base source and every nonnegative derivative direction. The statement is exact on a finite weakened graph and involves no limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt

open StatisticalMechanics.LeeYang
open StatisticalMechanics.PhaseDiagram
open Bridge.Prediction Bridge.Chain Bridge.Chain.Projection
open Bridge.Chain.Probe (pole pole_causal plus_signal minus_signal)
open Truncation (tags)
open scoped ComplexConjugate
variable {I E L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype L]
  {q ψ : I → ℝ} {b : L → I → ℝ} {h' p' : L → ℝ}

/-- The k-fold negative mark at x under the double charge tilt ψ and the source (h,p). -/
def value (g : Bridge.Graph I E) (q ψ : I → ℝ) (x : I) (b : L → I → ℝ) (h p : L → ℝ)
    (k : ℕ) : ℝ :=
  mean (LY.energy g q) fun σ =>
    let z := XY.points I σ
    (Complex.exp (∑ y, (ψ y:ℂ) * Clone.amplitude q z y ^ 2) *
      (-Complex.I * conj (Clone.amplitude q z x)) ^ k *
      Complex.exp (-Complex.I * source b q h p z)).re

/-- One more source insertion, in the direction (h',p'). -/
def slope (g : Bridge.Graph I E) (q ψ : I → ℝ) (x : I) (b : L → I → ℝ) (h p h' p' : L → ℝ)
    (k : ℕ) : ℝ :=
  mean (LY.energy g q) fun σ =>
    let z := XY.points I σ
    (Complex.exp (∑ y, (ψ y:ℂ) * Clone.amplitude q z y ^ 2) *
      ((-Complex.I * source b q h' p' z) *
        (-Complex.I * conj (Clone.amplitude q z x)) ^ k) *
      Complex.exp (-Complex.I * source b q h p z)).re

theorem exponent_pole (q ψ : I → ℝ) (σ : I → Spin 2) :
    exponent 0 (fun y => pole q y 1) ψ σ =
      ∑ y, (ψ y:ℂ) * Clone.amplitude q (XY.points I σ) y ^ 2 := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [plus_signal,mul_pow,neg_sq,Complex.I_sq,neg_one_mul,neg_neg]

theorem tags_marks (q : I → ℝ) (x : I) (k : ℕ) (σ : I → Spin 2) :
    tags 0 (List.replicate k (pole q x (-1))) σ =
      (-Complex.I * conj (Clone.amplitude q (XY.points I σ) x)) ^ k := by
  rw [tags,List.map_replicate,List.prod_replicate,minus_signal]

theorem value_eq (g : Bridge.Graph I E) (q ψ : I → ℝ) (x : I) (b : L → I → ℝ) (h p : L → ℝ)
    (k : ℕ) :
    value g q ψ x b h p k = tilted (LY.energy g q) 0 (fun y => pole q y 1) ψ (base b q h p)
      (List.replicate k (pole q x (-1))) := by
  simp only [value,tilted,exponent_pole,tags_marks,base_signal]

theorem slope_eq (g : Bridge.Graph I E) (q ψ : I → ℝ) (x : I) (b : L → I → ℝ)
    (h p h' p' : L → ℝ) (k : ℕ) :
    slope g q ψ x b h p h' p' k =
      tilted (LY.energy g q) 0 (fun y => pole q y 1) ψ (base b q h p)
        (base b q h' p' :: List.replicate k (pole q x (-1))) := by
  have ht (σ : I → Spin 2) : tags 0 (base b q h' p' :: List.replicate k (pole q x (-1))) σ =
      (-Complex.I * source b q h' p' (XY.points I σ)) *
        (-Complex.I * conj (Clone.amplitude q (XY.points I σ) x)) ^ k := by
    rw [← tags_marks,← base_signal]
    rfl
  simp only [slope,tilted,exponent_pole,ht,base_signal]

/-- Rayleigh comparison between consecutive marks at one site. -/
theorem compare (g : Bridge.Graph I E) (q : I → ℝ) (hψ : 0 ≤ ψ) (x : I) (hb : ∀ j, 0 ≤ b j)
    (h p : L → ℝ) (hh : 0 ≤ h') (hp : 0 ≤ p') (k : ℕ) :
    value g q ψ x b h p k * slope g q ψ x b h p h' p' (k+1) ≤
      slope g q ψ x b h p h' p' k * value g q ψ x b h p (k+1) := by
  let : Nonempty I := ⟨x⟩
  simp only [value_eq,slope_eq,List.replicate_succ]
  have hw : pole q x (-1) ∈ causal I 0 := pole_causal q x (by norm_num)
  have hr := rayleigh (u := fun y => pole q y 1) (LY.admits g q)
    (fun y => pole_causal q y (by norm_num)) hψ
    (base_none b q h p) (base_causal hb q hh hp) hw
    (k := List.replicate k (pole q x (-1))) fun a ha => (List.mem_replicate.mp ha).2 ▸ hw
  rw [mul_comm]
  exact hr.trans_eq (mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Definition
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Orthogonal mixing of two finite tables of white noise
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

abbrev Table (I : Type) := I → ℝ
abbrev normal := gaussianReal 0 1

def law (I : Type) [Fintype I] : Measure (Table I) :=
  Measure.pi fun _ => normal

instance probability (I : Type) [Fintype I] : IsProbabilityMeasure (law I) := by
  unfold law normal
  infer_instance

def turn (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a*p.1 + b*p.2,b*p.1-a*p.2)

theorem turn_preserving (hb : 0 ≤ b) (h : a^2+b^2 = 1) :
    MeasurePreserving (turn a b) (normal.prod normal) (normal.prod normal) := by
  let θ := Real.arcsin a
  have hc : Real.cos θ = b := by
    unfold θ
    rw [Real.cos_arcsin, show 1-a^2=b^2 by linarith,
      Real.sqrt_sq hb]
  have hs : Real.sin θ = a := Real.sin_arcsin (by nlinarith [sq_nonneg b])
    (by nlinarith [sq_nonneg b])
  have hμ : (∫ x, id x ∂normal) = 0 := integral_id_gaussianReal
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation θ) (normal.prod normal)
      (normal.prod normal) :=
    ⟨(ContinuousLinearMap.rotation θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self hμ θ⟩
  have he : turn a b = ContinuousLinearMap.rotation θ ∘ Prod.swap := by
    funext p
    simp only [turn,Function.comp_apply,ContinuousLinearMap.rotation_apply,
      Prod.fst_swap,Prod.snd_swap,hc,hs,smul_eq_mul]
    congr 1 <;> ring
  rw [he]
  exact hrot.comp Measure.measurePreserving_swap

def mix (a b : ℝ) (x y : Table I) : Table I := fun i => a*x i+b*y i

def exchange (a b : ℝ) (p : Table I × Table I) : Table I × Table I :=
  (mix a b p.1 p.2, fun i => b*p.1 i - a*p.2 i)

theorem preserving (I : Type) [Fintype I] (hb : 0 ≤ b) (h : a^2+b^2 = 1) :
    MeasurePreserving (exchange a b) ((law I).prod (law I)) ((law I).prod (law I)) := by
  have hi := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => normal) (fun _ => normal)
  exact hi.comp ((measurePreserving_pi _ _ (fun _ : I => turn_preserving hb h)).comp (hi.symm _))

theorem mix_preserving (I : Type) [Fintype I] (hb : 0 ≤ b) (h : a^2+b^2 = 1) :
    MeasurePreserving (fun p : Table I × Table I => mix a b p.1 p.2)
      ((law I).prod (law I)) (law I) :=
  measurePreserving_fst.comp (preserving I hb h)

omit [Fintype I] in
theorem mix_twice (h : a^2+b^2 = 1) (p : Table I × Table I) :
    mix a b (exchange a b p).1 (exchange a b p).2 = p.1 := by
  funext i
  simp only [mix,exchange]
  calc
    _ = (a^2+b^2)*p.1 i := by ring
    _ = _ := by rw [h,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end

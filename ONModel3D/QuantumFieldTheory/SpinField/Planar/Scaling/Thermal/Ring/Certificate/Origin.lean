module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Exponential

/-! At the initial plane we may forget both angular factors and keep
just the joint weight of a star and its reflected copy. The mean of
the reflected weight is the original mean. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {β t : ℝ} {a : Site} {A : Finset Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem mark_local (ha : a ∈ A) (t : ℝ) : Local A (mark A a t) := by
  intro σ τ h
  have he (x : Site) (hx : x ∈ A) : phase σ x = phase τ x := congrArg XY.point (h hx)
  have hs : score A a (phase σ) = score A a (phase τ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [he x hx, he a ha]
  rw [mark, mark, weight, weight, he a ha, hs]

private theorem weight_image (A : Finset Site) (a : Site) (t : ℝ) (n : Normal)
    (k : ℤ) (σ : SpinConfiguration 2) :
    weight (A.image (n.mirror k)) (n.mirror k a) t (phase σ) =
      weight A a t (phase (σ ∘ n.mirror k)) := by
  rw [weight, weight, score, score, Finset.sum_image (n.mirror_isometry k).injective.injOn]
  rfl

theorem mean_image (hr : IsReflectionPositiveState ν.toMeasure) (A : Finset Site)
    (a : Site) (t : ℝ) (n : Normal) (k : ℤ) :
    mean ν (A.image (n.mirror k)) (n.mirror k a) t = mean ν A a t := by
  have hm := n.mirror_preserving hr k
  have he := integral_map hm.aemeasurable
    (f := fun σ => weight A a t (phase σ)) (by
      rw [hm.map_eq]
      exact ((continuous_weight A a t).comp continuous_phase).aestronglyMeasurable)
  rw [hm.map_eq] at he
  simp only [mean, weight_image]
  exact he.symm

theorem echo_le_joint (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (k : ℤ) (A : Finset Site) (a : Site) (t : ℝ) :
    echo ν n k (mark A a t) ≤ joint ν A (A.image (n.mirror k)) a (n.mirror k a) t := by
  let B := A.image (n.mirror k)
  let b := n.mirror k a
  have he : reflect n k (mark A a t) = mark B b t := by
    funext σ
    rw [reflect, mark, mark, show B = _ from rfl, show b = _ from rfl, weight_image]
    rfl
  rw [echo, he, pair_formula, joint]
  let f := fun σ => weight A a t (phase σ) * weight B b t (phase σ)
  have hf : Continuous f := ((continuous_weight A a t).comp continuous_phase).fun_mul
    ((continuous_weight B b t).comp continuous_phase)
  have hc : Continuous fun σ => XY.re (phase σ a / phase σ b) :=
    XY.continuous_re.comp (((continuous_apply a).comp continuous_phase).div'
      ((continuous_apply b).comp continuous_phase))
  refine integral_mono ((hc.fun_mul hf).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    ((Complex.re_le_norm _).trans_eq (Circle.norm_coe _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

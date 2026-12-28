module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable

/-! # Moments of the strain after conditioning on the spins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {ν μ : Law} {r : ℕ} {T : Table I} {a B M : ℝ}

def factor (a B M : ℝ) (I : Type) [Fintype I] : ℝ :=
  (scorePrice a B * M ^ 3 * dimension I ^ 3) * (5 * dimension I) ^ 3

theorem factor_nonneg (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (I : Type) [Fintype I] :
    0 ≤ factor a B M I := by
  have hs := scorePrice_pos ha hB
  have hd := dimension_pos I
  unfold factor
  positivity

namespace Regular

theorem support_root (h : Regular ν r a B T) (M : ℝ) (c : Part) :
    DependsOn (root ν M c T) (box r : Set Site) := by
  intro σ τ he
  refine integral_congr_ae (.of_forall fun ξ => congrArg (strain ν M c T) ?_)
  funext u
  exact congrArg (· + ξ u) (h.support u he)

theorem measurable_root (h : Regular ν r a B T) (M : ℝ) (c : Part) :
    Measurable (root ν M c T) := by
  have hm : Measurable fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => report T p.1 p.2 :=
    Measurable.of_eval fun u =>
      (((h.signal ν (Or.inl rfl) u).measurable).comp measurable_fst).add
        ((measurable_pi_apply _).comp measurable_snd)
  exact (((h.measurable_strain M c).comp hm).stronglyMeasurable.integral_prod_right'
    (ν := noise I)).measurable

theorem root_sq (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (c : Part) (σ : SpinConfiguration 2) :
    (root ν M c T σ) ^ 2 ≤ (factor a B M I) ^ 2 *
      (1 + twelfth (fun u => T.signal u σ) + Fintype.card (I × Fin 2) * noiseMoment) := by
  let f := fun ξ => strain ν M c T (report T σ ξ)
  let x := fun u => T.signal u σ
  let W := fun ξ : I × Fin 2 → ℝ => (factor a B M I) ^ 2 *
    (1 + twelfth x + twelfth ξ)
  have hm : Measurable f := (h.measurable_strain M c).comp
    (Measurable.of_eval fun u => measurable_const.add (measurable_pi_apply u))
  have hw (ξ) : (f ξ) ^ 2 ≤ W ξ := by
    let _ : Nonempty I := ⟨T.root⟩
    have hb := strain_bound h ha hB hM c (report T σ ξ)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
    rw [mul_pow, ← pow_mul]
    unfold W factor
    rw [mul_pow (_ * _ * _), ← pow_mul, mul_assoc (_ ^ 2) (_ ^ _)]
    exact mul_le_mul_of_nonneg_left (size_six x ξ) (sq_nonneg _)
  have hi : Integrable W (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hs := hi.mono_nonneg (f := fun ξ => (f ξ) ^ 2)
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _) (.of_forall hw)
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs).integrable
    (by norm_num)
  refine (sq_average_le hf hs).trans ((integral_mono hs hi hw).trans_eq ?_)
  unfold W
  rw [integral_const_mul, integral_add (integrable_const _) (noise_integral I).1,
    integral_const, probReal_univ, one_smul, (noise_integral I).2]

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end

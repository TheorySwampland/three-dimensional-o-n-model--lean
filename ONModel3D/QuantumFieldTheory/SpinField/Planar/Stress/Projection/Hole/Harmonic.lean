module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First harmonic of the two-field weight

A positive circle function close to a constant has small normalized
first harmonic. The normalization is continuous under weak convergence
of spin laws because both angular integrals are fixed compact tests.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

private theorem positive {E : Type} [TopologicalSpace E] [CompactSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {F : E → ℝ} (hf : Continuous F) (hp : ∀ x, 0 < F x) : 0 < ∫ x, F x ∂ρ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Set.eq_univ_of_forall (s := Function.support F) (fun x => (hp x).ne'), measure_univ]
  exact zero_lt_one

theorem harmonic_zero : (∫ u, XY.re u ∂XY.uniform) = 0 := by
  have he := integral_mul_left_eq_self XY.re (-1 : Circle) (μ := XY.uniform)
  simp only [XY.re, neg_mul, one_mul, Circle.coe_neg, Complex.neg_re, integral_neg] at he
  exact neg_eq_self.mp he

theorem harmonic_abs (u : Circle) : |XY.re u| ≤ 1 :=
  (Complex.abs_re_le_norm u).trans_eq (Circle.norm_coe u)

theorem harmonic_bound {f : Circle → ℝ} (hf : Continuous f) (hp : ∀ u, 0 ≤ f u)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (h : ∀ u, |f u - L| ≤ δ * L) :
    (∫ u, XY.re u * f u ∂XY.uniform) ≤ 2 * δ * ∫ u, f u ∂XY.uniform := by
  have hi := hf.integrable_of_hasCompactSupport (μ := XY.uniform) (.of_compactSpace _)
  have hg : Integrable (fun u => XY.re u * f u) XY.uniform := (XY.continuous_re.mul hf).integrable_of_hasCompactSupport
    (μ := XY.uniform) (.of_compactSpace _)
  rcases le_total 1 (2*δ) with h₁ | h₁
  · refine (integral_mono hg hi (fun u =>
      mul_le_of_le_one_left (hp u) (le_trans (le_abs_self _) (harmonic_abs u)))).trans ?_
    exact le_mul_of_one_le_left (integral_nonneg hp) h₁
  have hl : L/2 ≤ ∫ u, f u ∂XY.uniform := by
    have hm := integral_mono (integrable_const (L/2)) hi (fun u => by
      linarith only [(abs_le.mp (h u)).1, mul_le_mul_of_nonneg_right h₁ hL])
    simpa only [integral_const, probReal_univ, one_smul] using hm
  have hb : (∫ u, XY.re u * f u ∂XY.uniform) ≤ δ*L := by
    have h0 : Integrable (fun u => XY.re u * L) XY.uniform := (XY.continuous_re.mul_const L).integrable_of_hasCompactSupport
      (μ := XY.uniform) (.of_compactSpace _)
    have he : ∀ u, XY.re u * f u - XY.re u * L ≤ δ * L := by
      intro u
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (harmonic_abs _)).trans (h _)
    have hm := integral_mono (hg.sub h0) (integrable_const _) he
    simpa only [Pi.sub_apply, integral_sub hg h0, integral_mul_const, harmonic_zero,
      zero_mul, sub_zero, integral_const, probReal_univ, one_smul] using hm
  linarith only [hb, mul_le_mul_of_nonneg_left hl hδ]

theorem moment_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (B A : Finset Site) (u : Circle) : 0 < moment ν t B A u :=
  positive ((soft_continuous t B 1).mul (soft_continuous t A u)) fun _ =>
    mul_pos (soft_pos _ _ _ _) (soft_pos _ _ _ _)

private theorem product_continuous (t : ℝ) (B A : Finset Site) :
    Continuous fun z : Circle × SpinConfiguration 2 =>
      soft t B 1 z.2 * soft t A z.1 z.2 := by
  refine ((soft_continuous t B 1).comp continuous_snd).mul ?_
  refine Continuous.rexp (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
  exact XY.continuous_re.comp ((XY.point.continuous.comp
    ((continuous_apply i).comp continuous_snd)).div' continuous_fst)

theorem moment_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (B A : Finset Site) : Continuous (moment ν t B A) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun u σ => soft t B 1 σ * soft t A u σ) isCompact_univ
    (product_continuous t B A).continuousOn (fun _ σ _ h => (h (Set.mem_univ σ)).elim))

theorem integral_moment_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (B A : Finset Site) : 0 < ∫ u, moment ν t B A u ∂XY.uniform :=
  positive (moment_continuous ν t B A) (moment_pos ν t B A)

theorem continuous_integral_moment (t : ℝ) (B A : Finset Site) {g : Circle → ℝ}
    (hg : Continuous g) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration 2) =>
      ∫ u, g u * moment ν t B A u ∂XY.uniform := by
  let H (u : Circle) (σ : SpinConfiguration 2) := g u * (soft t B 1 σ * soft t A u σ)
  have hc : Continuous (Function.uncurry H) :=
    (hg.comp continuous_fst).mul (product_continuous t B A)
  let G (σ : SpinConfiguration 2) := ∫ u, H u σ ∂XY.uniform
  have hG : Continuous G := continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun σ u => H u σ) isCompact_univ (hc.comp continuous_swap).continuousOn
    (fun _ u _ h => (h (Set.mem_univ u)).elim))
  refine (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨G, hG⟩ : C(SpinConfiguration 2, ℝ))).congr ?_
  intro ρ
  simp only [moment, ← integral_const_mul]
  exact (integral_integral_swap
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

def ghost (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (B A : Finset Site) : ℝ :=
  (∫ u, XY.re u * moment ν t B A u ∂XY.uniform) / ∫ u, moment ν t B A u ∂XY.uniform

theorem continuous_ghost (t : ℝ) (B A : Finset Site) :
    Continuous fun ν => ghost ν t B A := by
  have hd := continuous_integral_moment t B A (g := fun _ => 1) continuous_const
  simp only [one_mul] at hd
  exact (continuous_integral_moment t B A XY.continuous_re).div hd
    (fun ρ => (integral_moment_pos ρ t B A).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end

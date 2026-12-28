module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A summable inverse-cubic weight for the energy spectrum. Its
Laplace representation transfers the uniform two-point majorant to
the moments of the weighted measure, including the zeroth moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η r : ℝ} {σ : Measure ℝ}

theorem AxialMeasure.sigmaFinite (h : AxialMeasure σ μ) : SigmaFinite σ := by
  have := damping_finite.mpr (h.damp 1 one_pos)
  have he : damping (damping σ 1) (-1) = σ := by rw [damping_add, add_neg_cancel, damping_zero]
  rw [← he]
  exact SigmaFinite.withDensity_of_ne_top' (μ := damping σ 1)
    (f := fun x => ENNReal.ofReal (Real.exp (-(-1 * x)))) (fun _ => ENNReal.ofReal_ne_top)

namespace Cubic

def cost (t : ℝ) := t ^ 2 * Real.exp (-t)
def discount (x : ℝ) := (1 / (1 + x)) ^ 3 * Real.Gamma 3
def rate (n : ℕ) (P : FieldLaw 2) (t : ℝ) := cost t * line P (t + n)
def mode (n : ℕ) (x : ℝ) := discount x * Real.exp (-(n * x))

theorem discount_pos (hx : 0 ≤ r) : 0 < discount r := by unfold discount; positivity

private theorem formula {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), cost t * Real.exp (-((t + n) * x))) = mode n x := by
  have hp : 0 < 1 + x := by positivity
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0 : ℝ) < 3 by norm_num) hp
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at he
  simp only [Real.rpow_ofNat] at he
  rw [mode, discount, ← he, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [cost]
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem cost_integrable : IntegrableOn cost (Ioi 0) := by
  by_contra hn
  have hv : (∫ t in Ioi (0 : ℝ), cost t) = discount 0 := by
    simpa [mode] using formula (le_refl 0) 0
  rw [integral_undef hn] at hv
  exact (discount_pos le_rfl).ne hv

theorem majorant (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ P ∈ clusterLaws ν S p, ∀ n : ℕ, ∀ t : ℝ, 0 < t → ‖rate n P t‖ ≤ b t := by
  obtain ⟨B, hb, hu⟩ := hg.uniform_line hν hS hp
  refine ⟨fun t => B * (Real.exp (-t) + cost t),
    ((integrableOn_exp_neg_Ioi 0).add cost_integrable).const_mul B, ?_⟩
  intro P hP n t ht
  obtain ⟨hn, he⟩ := line_order hν hS hp hP ht (le_add_of_nonneg_right (Nat.cast_nonneg n))
  dsimp only [rate, cost]
  rw [Real.norm_of_nonneg (by positivity)]
  have hh := (mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans (hu P hP t ht)
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-t)).le]

theorem expression (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (n : ℕ)
    (hi : IntegrableOn (rate n μ) (Ioi 0)) :
    Integrable (mode n) (axialSpectrum μ) ∧
      (∫ x, mode n x ∂axialSpectrum μ) = ∫ t in Ioi (0 : ℝ), rate n μ t := by
  have h := physical hν hS hp hμ
  have := h.sigmaFinite
  let V := volume.restrict (Ioi (0 : ℝ))
  let f := fun q : ℝ × ℝ => cost q.1 * Real.exp (-((q.1 + n) * q.2))
  have he (t : ℝ) (ht : 0 < t) : (∫ x, f (t, x) ∂axialSpectrum μ) = rate n μ t := by
    dsimp only [f, rate]
    rw [integral_const_mul]
    exact congrArg (cost t * ·) (h.reads _ (by positivity))
  have hf : Integrable f (V.prod (axialSpectrum μ)) := by
    refine (integrable_prod_iff (by unfold f cost; fun_prop)).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (h.damp (t + n) (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n))).const_mul (cost t)
    · refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← he _ ht]
      apply integral_congr_ae
      exact ae_of_all _ fun x => (Real.norm_of_nonneg (by unfold f cost; positivity)).symm
  have hm : (fun x => ∫ t, f (t, x) ∂V) =ᵐ[axialSpectrum μ] mode n :=
    h.energy.mono fun _ hx => formula hx n
  refine ⟨hf.integral_prod_right.congr hm, ?_⟩
  rw [← integral_congr_ae hm, ← integral_prod_symm _ hf, integral_prod _ hf]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => he _ ht)

theorem continuous_mode (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (n : ℕ) :
    (∀ P ∈ clusterLaws ν S p, Integrable (mode n) (axialSpectrum P)) ∧
    ContinuousOn (fun P => ∫ x, mode n x ∂axialSpectrum P) (clusterLaws ν S p) := by
  obtain ⟨b, hb, hu⟩ := majorant hg hν hS hp
  let K := clusterLaws ν S p
  have hi (P) (hP : P ∈ K) : IntegrableOn (rate n P) (Ioi 0) := by
    have hc : ContinuousOn (rate n P) (Ioi 0) := by
      apply (show Continuous cost from by unfold cost; fun_prop).continuousOn.mul
      exact (continuous_line hν hS hp hP).comp (continuousOn_id.add continuousOn_const)
        (fun _ ht => add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n))
    exact hb.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hu P hP n _ ht)
  have := clusterLaws_metrizable hν hS hp
  refine ⟨fun P hP => (expression hν hS hp hP n (hi P hP)).1, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun P : K => ∫ t in Ioi (0 : ℝ), rate n P.val t) := by
    refine continuous_of_dominated (F := fun P : K => rate n P.val)
      (fun P => (hi _ P.property).aestronglyMeasurable)
      (fun P => (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hu _ P.property n _ ht)
      hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t + n := add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n)
    exact continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_line hν hS hp ht'))
  exact hc.congr fun P => (expression hν hS hp P.property n (hi _ P.property)).2.symm

end Cubic
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end

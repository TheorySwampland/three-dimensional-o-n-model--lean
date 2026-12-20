module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Gaussian
import Mathlib.Tactic.Ring

/-! The centered dyadic signal in longitudinal-zero/sparse.md, lines 10–16
and 34–55. The finite-dimensional source enters the Green form in block.md
(1) with a factor of the inverse side length squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

def cellSource (n : ℕ) : EuclideanSpace ℝ (Cell n) →ₗ[ℝ] Infrared.Source 1 where
  toFun w := ∑ i, w i • (Finsupp.single (site n i) (EuclideanSpace.single 0 1) : Infrared.Source 1)
  map_add' w v := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem pair_cellSource (n : ℕ) (w : EuclideanSpace ℝ (Cell n)) (g : Site → SpinSpace 1) :
    Infrared.pair (cellSource n w) g = ∑ i, w i * g (site n i) 0 := by
  change Infrared.pair (∑ i, w i •
    (Finsupp.single (site n i) (EuclideanSpace.single 0 1) : Infrared.Source 1)) g = _
  rw [Infrared.pair_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_single, Infrared.pair, Finsupp.sum_single_index,
    real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact inner_zero_left _

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {P : Spin N → ℝ} {a D : ℝ}

def oneReading (P : Spin N → ℝ) (s : Spin N) : SpinSpace 1 :=
  EuclideanSpace.single 0 (P s)

theorem continuous_oneReading (hP : Continuous P) : Continuous (oneReading P) := by
  change Continuous (fun s => WithLp.toLp 2 (Pi.single 0 (P s) : Fin 1 → ℝ))
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun i => ?_)
  simpa only [Fin.eq_zero i, Pi.single_eq_same] using hP

def cellSignal (n : ℕ) (P : Spin N → ℝ) (a : ℝ) (σ : SpinConfiguration N) :
    EuclideanSpace ℝ (Cell n) :=
  WithLp.toLp 2 (fun i => (P (σ (site n i)) - a) / (2 : ℝ)^n)

theorem continuous_cellSignal (n : ℕ) (hP : Continuous P) (a : ℝ) :
    Continuous (cellSignal n P a) :=
  (PiLp.continuous_toLp 2 (fun _ : Cell n => ℝ)).comp (continuous_pi fun i =>
    ((hP.comp (continuous_apply (site n i))).sub continuous_const).div_const _)

theorem evaluate_cellSource (n : ℕ) (P : Spin N → ℝ) (w : EuclideanSpace ℝ (Cell n))
    (σ : SpinConfiguration N) :
    PolynomialField.evaluate (oneReading P) (cellSource n w) σ =
      ∑ i, w i * P (σ (site n i)) := by
  rw [PolynomialField.evaluate, pair_cellSource]
  simp only [oneReading, EuclideanSpace.single, PiLp.single_eq_same]

theorem inner_cellSignal (ht : IsTranslationInvariant μ) (hP : Continuous P)
    (ha : a = ∫ σ, P (σ 0) ∂μ.toMeasure) (n : ℕ) (w : EuclideanSpace ℝ (Cell n))
    (σ : SpinConfiguration N) :
    ⟪w, cellSignal n P a σ⟫_ℝ =
      ((2 : ℝ)^n)⁻¹ * PolynomialField.center μ (oneReading P) (cellSource n w) σ := by
  have hmean (x : Site) : (∫ τ, P (τ x) ∂μ.toMeasure) = a := by
    have hc : Continuous (fun τ : SpinConfiguration N => P (τ 0)) := hP.comp (continuous_apply 0)
    have he := integral_map (ht x).aemeasurable hc.aestronglyMeasurable
    rw [(ht x).map_eq] at he
    simpa only [add_zero, ha] using he.symm
  have hi (i : Cell n) : Integrable (fun τ => w i * P (τ (site n i))) μ.toMeasure :=
    (continuous_const.mul (hP.comp (continuous_apply (site n i)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [PolynomialField.center, evaluate_cellSource, integral_finsetSum _ (fun i _ => hi i),
    integral_const_mul, hmean, ← Finset.sum_sub_distrib, Finset.mul_sum,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, cellSignal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cellSignal_mgf (ht : IsTranslationInvariant μ) (hP : Continuous P)
    (ha : a = ∫ σ, P (σ 0) ∂μ.toMeasure)
    (hb : PolynomialField.CenteredBound D μ (oneReading P)) (n : ℕ)
    (w : EuclideanSpace ℝ (Cell n)) :
    (∫ σ, Real.exp ⟪w, cellSignal n P a σ⟫_ℝ ∂μ.toMeasure) ≤
      Real.exp ((D / ((2 : ℝ)^n)^2 * Infrared.greenForm (cellSource n w)) / 2) := by
  simp only [inner_cellSignal ht hP ha]
  refine (hb (cellSource n w) ((2 : ℝ)^n)⁻¹).trans_eq ?_
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
end

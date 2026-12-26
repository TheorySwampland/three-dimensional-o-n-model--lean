module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Project

/-! Second and fourth moments of independent Gaussian readings. The
quadratic observable has conditional expectation equal to the squared
input summed over the chosen sites, plus the number of those sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

open scoped NNReal ENNReal

theorem memLp_square {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun x => f x ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow _)).mpr
  have h : MemLp f ((4:ℕ) : ℝ≥0∞) μ := by simpa using hf
  have hh := h.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  change Integrable (fun x => (f x ^ 2) ^ 2) μ
  simp only [← pow_mul, show (2:ℕ)*2 = 4 by norm_num]
  simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hh

theorem gaussian_square (a : ℝ) (v : ℝ≥0) :
    (∫ x, x^2 ∂gaussianReal a v) = a^2 + v := by
  have h := variance_eq_sub
    (memLp_id_gaussianReal' (μ := a) (v := v) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith only [h]

omit [DecidableEq T] in
theorem memLp_coordinate (Y : T → ℝ) (v : ℝ≥0) (i : T) :
    MemLp (fun x => (x i)^2) 2 (gaussian Y v) :=
  memLp_square ((memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun j => gaussianReal (Y j) v) i))

omit [DecidableEq T] in
theorem memLp_gaussian (Y : T → ℝ) (v : ℝ≥0) : MemLp observable 2 (gaussian Y v) :=
  memLp_finsetSum univ fun i _ => memLp_coordinate Y v i

omit [DecidableEq T] in
theorem integral_gaussian (Y : T → ℝ) (v : ℝ≥0) :
    (∫ x, observable x ∂gaussian Y v) = ∑ i, ((Y i)^2 + v) := by
  unfold observable
  rw [integral_finsetSum _ fun i _ => (memLp_coordinate Y v i).integrable (by norm_num)]
  refine sum_congr rfl fun i _ => ?_
  exact (integral_preserving (measurePreserving_eval (fun j => gaussianReal (Y j) v) i)
    (f := fun x => x^2) (by fun_prop)).trans (gaussian_square _ _)

omit [Fintype T] [DecidableEq T] in
theorem integrable_obs (S : Finset T) (Y : T → ℝ) :
    Integrable (fun x => phi S Y x * observable x) :=
  (channel_density S Y).integrable ((memLp_gaussian _ _).integrable (by norm_num))

omit [Fintype T] [DecidableEq T] in
theorem integrable_obs_sq (S : Finset T) (Y : T → ℝ) :
    Integrable (fun x => phi S Y x * (observable x)^2) :=
  (channel_density S Y).integrable (memLp_gaussian _ _).integrable_sq

omit [Fintype T] [DecidableEq T] in
theorem channel_obs (S : Finset T) (Y : T → ℝ) :
    (∫ x, observable x ∂channel S Y) = signal S Y + S.card := by
  rw [channel, integral_gaussian, sum_add_distrib]
  simp only [read, signal, NNReal.coe_one, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one]
  exact congrArg (· + (S.card : ℝ)) (sum_attach S (fun i => Y i ^ 2))

omit [Fintype T] [DecidableEq T] in
theorem integral_obs (S : Finset T) (Y : T → ℝ) :
    (∫ x, phi S Y x * observable x) = signal S Y + S.card :=
  ((channel_density S Y).integral observable).symm.trans (channel_obs S Y)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end

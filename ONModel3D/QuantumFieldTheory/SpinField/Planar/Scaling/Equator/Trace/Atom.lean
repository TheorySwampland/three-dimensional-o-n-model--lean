module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Low
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Moment
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A finite list of positive channels for a reflected spin moment.
The bins use unit intervals in the energy variable. The final bin
contains the entire remaining tail, so the heat sum is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Transfer

open MeasureTheory

abbrev Interval := Set.Icc (0 : ℝ) 1

variable (μ : FiniteMeasure Interval) (N : ℕ)

def bin (x : Interval) : Fin (N + 1) :=
  ⟨min ⌊-Real.log (x.val ^ N)⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def weight (i : Fin (N + 1)) (x : Interval) : ℝ :=
  if bin N x = i then x.val ^ N else 0

def mass (i : Fin (N + 1)) : ℝ := ∫ x, weight N i x ∂μ.toMeasure

theorem mass_nonneg (i : Fin (N + 1)) : 0 ≤ mass μ N i := by
  apply integral_nonneg
  intro x
  unfold weight
  split
  · exact pow_nonneg x.property.1 N
  · exact le_rfl

def band : Band where
  n := N + 1
  energy i := i.val
  positive _ := Nat.cast_nonneg _
  vacuum i := Real.sqrt (Real.exp i.val * mass μ N i)

theorem integrable_power : Integrable (fun x : Interval => x.val ^ N) μ.toMeasure :=
  (continuous_subtypeVal.pow N).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_weight (i : Fin (N + 1)) : Integrable (weight N i) μ.toMeasure := by
  have hm : Measurable (fun x : Interval => ⌊-Real.log (x.val ^ N)⌋₊) :=
    Nat.measurable_floor.comp (Real.measurable_log.comp
      (continuous_subtypeVal.pow N).measurable).neg
  let cut (k : ℕ) : Fin (N + 1) := ⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hb : Measurable (bin N) := (measurable_of_countable (f := cut)).comp hm
  have hx := measurableSet_eq_fun hb (measurable_const (a := i))
  have he : weight N i = {x | bin N x = i}.indicator (fun x => x.val ^ N) := by
    funext x
    simp [weight, Set.indicator]
  rw [he]
  exact (integrable_power μ N).indicator hx

theorem combine (f : Fin (N + 1) → ℝ) :
    ∑ i, f i * mass μ N i = ∫ x, f (bin N x) * x.val ^ N ∂μ.toMeasure := by
  simp only [mass, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (integrable_weight μ N i).const_mul (f i))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [weight]

theorem channel (i : Fin (N + 1)) :
    Real.exp (-(band μ N).energy i) * (band μ N).vacuum i ^ 2 = mass μ N i := by
  dsimp only [band]
  rw [Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (mass_nonneg μ N i)),
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem heat : (band μ N).heat = ∫ x, x.val ^ N ∂μ.toMeasure := by
  change (∑ i : Fin (N + 1), Real.exp (-(band μ N).energy i) * (band μ N).vacuum i ^ 2) = _
  simp only [channel]
  simpa only [one_mul] using combine μ N (fun _ => 1)

theorem low (L : ℝ) : (band μ N).low L =
    ∫ x, if ((bin N x).val : ℝ) ≤ L then x.val ^ N else 0 ∂μ.toMeasure := by
  refine Eq.trans ?_ ((combine μ N fun i => if (i.val : ℝ) ≤ L then 1 else 0).trans ?_)
  · change (∑ i : Fin (N + 1), (band μ N).part L i * (band μ N).vacuum i ^ 2) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if (i.val : ℝ) ≤ L then Real.exp (-(band μ N).energy i) else 0) *
      (band μ N).vacuum i ^ 2 = _
    simp only [ite_mul, channel, one_mul, zero_mul]
  · simp only [ite_mul, one_mul, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Transfer
end

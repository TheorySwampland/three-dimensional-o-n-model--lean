module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel

/-! A separate reflection of each internal coordinate gives exact
vanishing for all words with an odd label multiplicity. Their speed
is identically zero at all real times, including all changes of unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation.Lattice (value value_eq term)

theorem odd_label {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hs : IsSpinSymmetric ν) {n : ℕ} (l : Fin n → Fin N) (k : Fin N)
    (hk : Odd (Finset.univ.filter fun j => l j = k).card) (x : Fin n → Site) :
    spinMoment ν l x = 0 := by
  let V (i : Fin N) : ℝ ≃ₗᵢ[ℝ] ℝ :=
    if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrRight 2 V
  let s i := if l i = k then (-1 : ℝ) else 1
  have he : ∏ i, s i = -1 := by
    unfold s
    rw [← Finset.prod_filter, Finset.prod_const, hk.neg_one_pow]
  have hv (σ : SpinConfiguration N) (i) :
      (rotate U σ (x i)).val (l i) = s i * (σ (x i)).val (l i) := by
    change V (l i) ((σ (x i)).val (l i)) = _
    by_cases h : l i = k
    · simp [s, V, h]
    simp [s, V, h]
  have h := hs.integral_rotate U (continuous_spinProduct l x)
  simp only [hv, Finset.prod_mul_distrib, he, neg_one_mul, integral_neg] at h
  unfold spinMoment
  linarith

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {i : Separate.Test} {k : Fin 2}

theorem read_zero_of_odd (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : Odd (Finset.univ.filter fun j => i.l j = k).card)
    (z : Spacing → Spacing) (a : Spacing) : Separate.read i (law ν S z a) = 0 := by
  have hi := Mesh.input_of_free hν
  let w := varianceUnit ν hi.positive.twoPoint_nonneg
  have hv : value ν a i.l i.f = 0 := by
    simp only [value, term, odd_label hi.symmetric i.l k hk, mul_zero, tsum_zero]
  have he := value_eq i.l i.f hν hS (-Real.log a.val)
  rw [boxLaw, Speed.spacing_neg_log] at he
  have hz : Separate.read i (law ν S w a) = 0 := he.symm.trans hv
  rw [law_change ν hS w z a, Separate.read, FirstZero.Ball.RealWord, mixedMoment_map_smul]
  exact mul_eq_zero_of_right _ hz

theorem residual_zero_of_odd (hν : IsFreeBoundaryState betaChi ν)
    (hk : Odd (Finset.univ.filter fun j => i.l j = k).card)
    (p : RealTest) (a : Spacing) : residual ν a p i = 0 := by
  simp only [residual, transported, velocity, displacement, value, term,
    odd_label (Mesh.input_of_free hν).symmetric i.l k hk, sub_self, mul_zero, zero_mul,
    Finset.sum_const_zero, tsum_zero, zero_div]

private theorem constant_bound (H : ℝ → ℝ) (β c : ℝ) :
    Speed.Bound H β (fun _ => c) := by
  exact ⟨0, le_rfl, Eventually.of_forall fun t => ⟨(hasDerivAt_const t c).differentiableAt,
    by rw [(hasDerivAt_const t c).deriv, abs_zero, zero_mul]⟩⟩

theorem all_bounds_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (H : ℝ → ℝ) (β : ℝ) :
    (∀ i : Separate.Test, Speed.Bound H β (fun t => Separate.read i (law ν S z (spacing t)))) ↔
      ∀ i : Separate.Test, 0 < i.n → (∀ k, Even (Finset.univ.filter fun j => i.l j = k).card) →
        Speed.Bound H β (fun t => Separate.read i (law ν S z (spacing t))) := by
  refine ⟨fun h i _ _ => h i, fun h i => ?_⟩
  by_cases he : ∀ k, Even (Finset.univ.filter fun j => i.l j = k).card
  · rcases Nat.eq_zero_or_pos i.n with h0 | hp
    · have hv (t : ℝ) : Separate.read i (law ν S z (spacing t)) = 1 := by
        have : IsEmpty (Fin i.n) := by rw [h0]; infer_instance
        simp [Separate.read, FirstZero.Ball.RealWord, mixedMoment]
      simp only [hv]
      exact constant_bound _ _ _
    exact h i hp he
  push Not at he
  obtain ⟨k, hk⟩ := he
  have hz := read_zero_of_odd hν hS (i := i) (k := k) hk z
  simp only [hz]
  exact constant_bound _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

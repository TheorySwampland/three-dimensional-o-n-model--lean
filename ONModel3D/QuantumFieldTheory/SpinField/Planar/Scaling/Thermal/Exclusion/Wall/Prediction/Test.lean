module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Wall

/-! A dual criterion for the near-source response. It uses only the
original normalized bond paired with tests of the spins on one layer
in a finite free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

open MeasureTheory Filter
open Stress.Fixed (predictionWall gibbsAverage IsBoundedObservable integral_wall_mul_gibbsAverage)
open Stress.Fixed.Construction (freeCube wall_dependsOn)

variable {r : ℕ} {F : Probe} {D ε δ : ℝ}

/-- A scalar reading on one layer, bounded by one. -/
structure Test (r : ℕ) (H : Probe) : Prop where
  measurable : Measurable H
  localize : DependsOn H (predictionWall r)
  bound : ∀ σ, |H σ| ≤ 1

def size (r : ℕ) (H : Probe) := ∫ σ, |H σ| ∂(freeCube r).toMeasure

def pair (r : ℕ) (F H : Probe) := ∫ σ, H σ * F σ ∂(freeCube r).toMeasure

theorem Test.bounded {H : Probe} (h : Test r H) : IsBoundedObservable H :=
  ⟨h.measurable, 1, h.bound⟩

private def sign (D z : ℝ) : ℝ :=
  if D < z then 1 else if z < -D then -1 else 0

private theorem sign_bound (D z : ℝ) : |sign D z| ≤ 1 := by
  unfold sign
  split_ifs <;> simp

private theorem sign_eq (hD : 0 ≤ D) (z : ℝ) :
    sign D z * z = max 0 (|z| - D) + D * |sign D z| := by
  by_cases hp : D < z
  · simp only [sign, ite_eq_left hp, one_mul, abs_one, mul_one, abs_of_nonneg (hD.trans hp.le),
      max_eq_right (sub_nonneg.mpr hp.le), sub_add_cancel]
  by_cases hn : z < -D
  · rw [abs_of_neg (hn.trans_le (neg_nonpos.mpr hD)),
      max_eq_right (sub_nonneg.mpr (by linarith : D ≤ -z))]
    simp [sign,hp,hn]
  have hz : |z| ≤ D := abs_le.mpr ⟨le_of_not_gt hn,le_of_not_gt hp⟩
  simp [sign,hp,hn,max_eq_left (sub_nonpos.mpr hz)]

private theorem excess_integrable (hf : IsBoundedObservable F) (r : ℕ) (D : ℝ) :
    Integrable (fun σ => max 0 (|gibbsAverage (box (r-1)) F σ| - D)) (freeCube r).toMeasure :=
  (integrable_const (0 : ℝ)).sup
    (((hf.gibbsAverage _).integrable (freeCube r)).abs.sub (integrable_const D))

/-- The additive error is optimal, being realized by the signed test
outside the clipping interval. -/
theorem excess_iff (hr : 0 < r) (hf : IsBoundedObservable F)
    (hd : DependsOn F (box r : Set Site)) (hD : 0 ≤ D) :
    excess F r D ≤ ε ↔ ∀ H, Test r H → |pair r F H| ≤ ε + D * size r H := by
  let Z := gibbsAverage (box (r-1)) F
  have hz : IsBoundedObservable Z := hf.gibbsAverage _
  have hw : DependsOn Z (predictionWall r) := wall_dependsOn hr hf.1 hd
  have he := excess_integrable hf r D
  constructor
  · intro h H hH
    have hp := hH.bounded
    rw [pair, ← integral_wall_mul_gibbsAverage hr hp hH.localize hf]
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans ?_ (add_le_add h (le_refl _))
    rw [excess, size, ← integral_const_mul, ← integral_add he
      (((hp.integrable (freeCube r)).abs).const_mul D)]
    refine integral_mono ((hp.mul hz).integrable (freeCube r)).abs
      (he.add (((hp.integrable (freeCube r)).abs).const_mul D)) fun σ => ?_
    rw [abs_mul]
    have ha : |Z σ| ≤ max 0 (|Z σ| - D) + D := sub_le_iff_le_add.mp (le_max_right ..)
    refine (mul_le_mul_of_nonneg_left ha (abs_nonneg (H σ))).trans ?_
    rw [mul_add, mul_comm _ D]
    exact add_le_add (mul_le_of_le_one_left (le_max_left ..) (hH.bound σ)) le_rfl
  · intro h
    let H := fun σ => sign D (Z σ)
    have hH : Test r H := by
      refine ⟨?_, fun _ _ hστ => congrArg (sign D) (hw hστ), fun _ => sign_bound ..⟩
      exact Measurable.ite (measurableSet_lt measurable_const hz.1) measurable_const
        (Measurable.ite (measurableSet_lt hz.1 measurable_const) measurable_const measurable_const)
    have hp := (le_abs_self _).trans (h H hH)
    rw [pair, ← integral_wall_mul_gibbsAverage hr hH.bounded hH.localize hf] at hp
    have ht : (∫ σ, H σ * Z σ ∂(freeCube r).toMeasure) = excess F r D + D * size r H := by
      rw [excess, size, ← integral_const_mul, ← integral_add he
        (((hH.bounded.integrable (freeCube r)).abs).const_mul D)]
      exact integral_congr_ae (.of_forall fun σ => sign_eq hD (Z σ))
    exact le_of_add_le_add_right (ht.symm.trans_le hp)

/-- A small mean absolute detector value bounds the bond response.
No conditional expectation appears in this criterion. -/
def Rare (r : ℕ) (F : Probe) (ε δ : ℝ) : Prop :=
  ∀ H, Test r H → size r H ≤ δ → |pair r F H| ≤ ε

theorem Rare.excess_le (h : Rare r F ε δ) (hr : 0 < r) (hf : IsBoundedObservable F)
    (hd : DependsOn F (box r : Set Site)) (hε : 0 < ε) (hδ : 0 < δ) :
    excess F r (ε / δ) ≤ ε := by
  refine (excess_iff hr hf hd (by positivity)).mpr fun H hH => ?_
  have hn : 0 ≤ size r H := integral_nonneg fun _ => abs_nonneg _
  by_cases hm : size r H ≤ δ
  · exact (h H hH hm).trans (le_add_of_nonneg_right (by positivity))
  let u := δ / size r H
  have hs := hδ.trans (lt_of_not_ge hm)
  have hu : 0 < u := div_pos hδ hs
  have hG : Test r (fun σ => u * H σ) := by
    refine ⟨measurable_const.mul hH.measurable, fun _ _ he => congrArg (u * ·) (hH.localize he), ?_⟩
    intro σ
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hs).mpr (lt_of_not_ge hm).le)).trans (hH.bound σ)
  have hsize : size r (fun σ => u * H σ) ≤ δ := by
    simp only [size, abs_mul, abs_of_pos hu, integral_const_mul]
    exact (div_mul_cancel₀ δ hs.ne').le
  have hp := h _ hG hsize
  simp only [pair, mul_assoc, integral_const_mul, abs_mul, abs_of_pos hu] at hp
  refine le_add_of_nonneg_of_le hε.le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
  change δ / size r H * |pair r F H| ≤ ε at hp
  rw [div_mul_eq_mul_div] at hp
  exact (div_le_iff₀ hs).mp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction

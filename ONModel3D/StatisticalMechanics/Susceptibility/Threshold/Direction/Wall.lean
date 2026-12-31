module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Vector
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Control of the two separate predictions in a common local free law.
The remote estimate only needs to hold for readings supported in the
chosen region. The separation index is the outer limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter MeasureTheory Synchronous
open scoped ENNReal Topology

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

def moment (ν : Law) (p : ℝ≥0∞) (V : Reading) : ℝ :=
  (eLpNorm V p ν.toMeasure).toReal

theorem moment_mul (ν : Law) (p : ℝ≥0∞) (V W : Reading) :
    moment ν p (V * W) ≤ moment ν (2*p) V * moment ν (2*p) W := by
  have : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  have hv : MemLp V (2*p) ν.toMeasure :=
    V.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hw : MemLp W (2*p) ν.toMeasure :=
    W.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  unfold moment
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hw.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hv.aestronglyMeasurable hw.aestronglyMeasurable)

/-- Coordinates of the two predictions and the common reference law. -/
structure Wall where
  X : ℕ × ℕ → Fin 2 → Reading
  Z : ℕ × ℕ → Fin 2 → Reading
  ν : ℕ → Law
  p : ℝ≥0∞
  support : ℕ → Reading → Prop

namespace Wall

/-- The first reading already includes the inverse separation.
There is no small factor required of the distant magnetic leg. -/
structure Small (P : Wall) : Prop where
  inner : ∀ k, Tendsto (fun q => moment (P.ν q.2) (2*P.p) (P.X q k))
    (atTop.curry atTop) (𝓝 0)
  outer : ∃ B : ℝ, ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
    ∀ k, moment (P.ν q.2) (2*P.p) (P.Z q k) ≤ B
  supported : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, ∀ k, P.support q.2 (P.X q k * P.Z q k)

/-- A finite moment estimate on local readings, uniform in the mesh. -/
def Bound (P : Wall) (L : ℕ → Reading →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ V, P.support i V →
    |L i V| ≤ C * moment (P.ν i) P.p V

variable {P : Wall} {L : ℕ → Reading →ₗ[ℝ] ℝ}

private theorem one_zero (hs : P.Small) (hb : P.Bound L) (k : Fin 2) :
    Tendsto (fun q : ℕ × ℕ => L q.2 (P.X q k * P.Z q k)) (atTop.curry atTop) (𝓝 0) := by
  obtain ⟨B,hB⟩ := hs.outer
  obtain ⟨C,hC,hb⟩ := hb
  have h := ((hs.inner k).mul_const B).const_mul C
  rw [zero_mul,mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  have hb' : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, ∀ V, P.support q.2 V →
      |L q.2 V| ≤ C * moment (P.ν q.2) P.p V :=
    eventually_curry_iff.mpr (.of_forall fun _ => hb)
  filter_upwards [hB,hb',hs.supported] with q hq hV hlocal
  rw [Real.norm_eq_abs]
  exact (hV _ (hlocal k)).trans (mul_le_mul_of_nonneg_left
    ((moment_mul _ _ _ _).trans (mul_le_mul_of_nonneg_left (hq k) ENNReal.toReal_nonneg)) hC)

theorem Small.zero (hs : P.Small) (hb : P.Bound L) :
    Tendsto (fun q : ℕ × ℕ => ∑ k, L q.2 (P.X q k * P.Z q k))
      (atTop.curry atTop) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun k _ => one_zero hs hb k)

end Wall

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end

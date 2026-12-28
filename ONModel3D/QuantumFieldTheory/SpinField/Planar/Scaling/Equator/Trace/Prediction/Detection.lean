module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Scale
import Mathlib.Tactic.Linarith

/-! # A uniform finite-cost test from detection along subsequences

If no test works at a fixed accuracy, a diagonal family of failed
matches forces every positive-fraction mirror reading to vanish. A
quantity detected by those readings is then matched by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

variable {X : ℕ → Mirror ν} {a : ℕ → ℝ} {ε : ℝ}

/-- Each entry measures a positive fraction of the chosen outer radius.
The comparison only needs some shorter positive separation with bounded
reflected square. -/
def Samples (X : ℕ → Mirror ν) (Y : ℝ → ℕ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → ∃ (d : ℕ) (B : ℝ), ∀ᶠ j in atTop,
    ∃ m k : ℕ, j+1 ≤ m*d ∧ (X j).trace.square k ≤ B ∧
      (X j).trace.square (m+k) = (Y u j)^2

def Match (X : ℕ → Mirror ν) (a : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ (d : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ j in atTop, Fits (X j) j d B ε (a j)

theorem detected {Y : ℝ → ℕ → ℝ} (he : 0 ≤ ε) (hx : Samples X Y)
    (ha : ∃ C, ∀ᶠ j in atTop, |a j| ≤ C)
    (hd : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (∀ u : ℝ, 0 < u → u < 1 → Tendsto (Y u ∘ φ) atTop (𝓝 0)) →
        ∀ᶠ i in atTop, |a (φ i)| ≤ ε) :
    Match X a ε := by
  by_contra hn
  have hfail (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ¬ Fits (X j) j i i ε (a j) := by
    by_contra! h
    exact hn ⟨i,i,Nat.cast_nonneg _,eventually_atTop.mpr ⟨i,h⟩⟩
  choose φ hφ hbad using hfail
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := ha
  have hz (u : ℝ) (hu : 0 < u) (hu' : u < 1) : Tendsto (Y u ∘ φ) atTop (𝓝 0) := by
    obtain ⟨d,B,hb⟩ := hx u hu hu'
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hlim.eventually hb,hlim.eventually hC,eventually_ge_atTop d,
      ht.eventually_ge_atTop B,ht.eventually_ge_atTop (C^2/δ^2)] with i hi hc hd' hh hf
    obtain ⟨m,k,hm,hk,hy⟩ := hi
    rw [Function.comp_apply,Real.dist_eq,sub_zero]
    by_contra! h
    apply hbad i
    refine exact_fit he (hm.trans (Nat.mul_le_mul_left m hd')) (hk.trans hh) ?_ ?_
    · rw [hy]
      exact sq_pos_of_ne_zero (abs_pos.mp (hδ.trans_le h))
    rw [hy,← sq_abs (a _)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans ?_
    refine ((div_le_iff₀ (sq_pos_of_pos hδ)).mp hf).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ.le h 2).trans_eq (sq_abs _))
      (Nat.cast_nonneg _)
  obtain ⟨d,B,hb⟩ := hx (1/2) (by norm_num) (by norm_num)
  obtain ⟨i,⟨m,k,hm,hk,_⟩,hs,hd',hh⟩ :=
    ((hlim.eventually hb).and ((hd φ hlim hz).and ((eventually_ge_atTop d).and
      (ht.eventually_ge_atTop B)))).exists
  exact hbad i (small (Nat.cast_nonneg _) (hm.trans (Nat.mul_le_mul_left m hd')) (hk.trans hh) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end

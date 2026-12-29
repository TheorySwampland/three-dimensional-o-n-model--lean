module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Powers.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Fit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Diagonal
import Mathlib.Tactic.Positivity

/-! A single sequence of bounded reports fits every fixed moment,
using the finite fit at a degree that increases along the original mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Filter MeasureTheory Stress.Fixed
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {P : ℕ → Observable} {Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

/-- Retain a bounded square-norm representative while sending every
fixed signed moment of the residual to zero. -/
theorem powers (hP : ∀ i, IsBoundedObservable (P i)) (hY : ∀ i, Continuous (Y i))
    (hB : 0 ≤ B) (h : MomentBound ν P Y B) :
    ∃ Z : ℕ → Observable, (∀ i, IsBoundedObservable (Z i)) ∧
      (∀ i, Cube.l2 ν.toMeasure (Z i) ≤ 2 * B) ∧ Gap.Report.Powers ν (fun i => P i - Z i) Y := by
  classical
  let ε (d : ℕ) : ℝ := 1 / ((d : ℝ) + 1)
  let Fits (d i : ℕ) (Z : Observable) : Prop :=
    ∀ b : Index m d, |∫ σ, (P i σ - Z σ) * monomial b (Y i σ) ∂ν.toMeasure| ≤ 2 * ε d
  let Good (d i : ℕ) : Prop :=
    ∃ Z : Observable, IsBoundedObservable Z ∧ Cube.l2 ν.toMeasure Z ≤ 2 * B ∧ Fits d i Z
  have hε (d : ℕ) : 0 < ε d := by dsimp [ε]; positivity
  have hg (d : ℕ) : ∀ᶠ i in atTop, Good d i := by
    filter_upwards [h d (ε d) (hε d)] with i hi
    have hm (b : Index m d) : IsBoundedObservable (fun σ => monomial b (Y i σ)) :=
      .of_continuous (continuous_finsetProd _ fun j _ => (continuous_apply (b.2 j)).comp (hY i))
    exact fit (hP i) hm hB (hε d) hi
  obtain ⟨d, hd, hgood⟩ := Construction.Recovery.slow_index hg
  have hchoose (i : ℕ) : ∃ Z : Observable, IsBoundedObservable Z ∧
      Cube.l2 ν.toMeasure Z ≤ 2 * B ∧ (Good (d i) i → Fits (d i) i Z) := by
    by_cases hi : Good (d i) i
    · obtain ⟨Z, hz, hn, hf⟩ := hi
      exact ⟨Z, hz, hn, fun _ => hf⟩
    · refine ⟨0, .of_continuous continuous_const, ?_, fun hf => (hi hf).elim⟩
      have hzero : Cube.l2 ν.toMeasure (0 : Observable) = 0 := by simp [Cube.l2]
      rw [hzero]
      exact mul_nonneg zero_le_two hB
  choose Z hZ hnorm hfit using hchoose
  refine ⟨Z, hZ, hnorm, powers_of_monomials (fun i => (hP i).sub (hZ i)) hY ?_⟩
  intro r b
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (he.comp hd).const_mul (2 : ℝ)
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd.eventually_ge_atTop r, hgood] with i hi hi'
  let j : Index m (d i) := ⟨⟨r, Nat.lt_succ_of_le hi⟩, b⟩
  rw [Real.dist_eq, sub_zero]
  exact hfit i hi' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

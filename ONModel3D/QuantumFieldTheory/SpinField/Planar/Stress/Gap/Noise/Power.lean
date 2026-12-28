module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Series

/-!
# Real polynomial tests suffice for the noisy report

The projection onto each coordinate gives a moment bound on the
whole finite table. The same pressure bound at arbitrary real linear
combinations justifies the characteristic-function expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

open Metric
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

variable {P : ℕ → Observable} {Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)}

def Pressure (ν : ProbabilityMeasure (SpinConfiguration 2))
    (P : ℕ → Observable) (Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)) : Prop :=
  ∀ L : StrongDual ℝ (Fin m → ℝ), ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
    (∫ σ, |P k σ| * Real.exp (2 * |L (Y k σ)|) ∂ν.toMeasure) ≤ B

def Powers (ν : ProbabilityMeasure (SpinConfiguration 2))
    (P : ℕ → Observable) (Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)) : Prop :=
  ∀ (L : StrongDual ℝ (Fin m → ℝ)) (r : ℕ),
    Tendsto (fun k => ∫ σ, P k σ * L (Y k σ) ^ r ∂ν.toMeasure) atTop (𝓝 0)

private theorem norm_square (v : Fin m → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ i, Real.exp (2 * |v i|) := by
  have hn : 0 ≤ ∑ i, Real.exp (2 * |v i|) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (Real.sq_sqrt hn)
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.le_sqrt_of_sq_le ?_
  have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |v i|)
  have hv : |v i| ^ 2 ≤ Real.exp (2 * |v i|) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  exact hv.trans (Finset.single_le_sum (f := fun j => Real.exp (2 * |v j|))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))

theorem Pressure.moment (hp : Pressure ν P Y)
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      (∫ σ, |P k σ| * momentWeight (Y k) σ ∂ν.toMeasure) ≤ B := by
  obtain ⟨B, hB, hb⟩ := hp 0
  simp only [zero_apply, abs_zero, mul_zero, Real.exp_zero, mul_one] at hb
  choose D hd hh using fun i : Fin m => hp (ContinuousLinearMap.proj i)
  refine ⟨B + ∑ i, D i, add_nonneg hB.le (Finset.sum_nonneg fun _ _ => (hd _).le), ?_⟩
  filter_upwards [hb, eventually_all.mpr hh] with k hk hk'
  have hi (i : Fin m) : Integrable (fun σ => |P k σ| * Real.exp (2 * |Y k σ i|)) ν.toMeasure :=
    integrable_pressure ν (hP k) ((continuous_apply i).comp (hY k))
  let f := fun i σ => |P k σ| * Real.exp (2 * |Y k σ i|)
  calc
    _ ≤ ∫ σ, |P k σ| + ∑ i, f i σ ∂ν.toMeasure := by
      refine integral_mono (momentWeight_integrable ν (hP k) (hY k))
        (((hP k).integrable ν).abs.add (integrable_finsetSum _ (fun i _ => hi i))) fun σ => ?_
      change |P k σ| * (1 + ‖Y k σ‖ ^ 2) ≤ |P k σ| + _
      simp only [f, mul_add, mul_one, ← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_square _) (abs_nonneg _)) _
    _ ≤ _ := by
      rw [integral_add ((hP k).integrable ν).abs (integrable_finsetSum _ (fun i _ => hi i)),
        integral_finsetSum _ (fun i _ => hi i)]
      exact add_le_add hk (Finset.sum_le_sum fun i _ => hk' i)

theorem Powers.oscillatory (hz : Powers ν P Y) (hp : Pressure ν P Y)
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k)) :
    Oscillatory ν P Y := by
  intro L
  obtain ⟨_, _, h⟩ := hp L
  exact exponential_limit hP (fun k => L.continuous.comp (hY k)) h (hz L)

theorem Powers.smoothed_zero (hz : Powers ν P Y) (hp : Pressure ν P Y)
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k))
    (hn : noise.toMeasure ≪ volume) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
      |∫ σ, P k σ * smooth noise w (Y k σ) ∂ν.toMeasure| ≤ d := by
  obtain ⟨_, hB, hb⟩ := hp.moment hP hY
  exact (hz.oscillatory hp hP hY).smooth_zero hP hY hB hb hn hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end

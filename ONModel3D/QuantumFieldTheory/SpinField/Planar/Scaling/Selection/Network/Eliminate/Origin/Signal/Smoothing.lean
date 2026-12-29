module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Reflect

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Filter MeasureTheory Stress.Fixed
open Stress.Fixed.Gap.Report (Pressure Powers integrable_pressure smooth Test smooth_test)
open Recovery.Separation.Transfer (product_bound)
open Current.Lattice.Layer (bounded_memLp)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {m : ℕ} {B : ℝ} {ν : ProbabilityMeasure Ω} {P Z : ℕ → Observable}
    {Y : ℕ → Ω → (Fin m → ℝ)}

theorem residual (hP : ∀ i, IsBoundedObservable (P i))
    (hY : ∀ i, Continuous (Y i)) (hZ : ∀ i, IsBoundedObservable (Z i))
    (hB : 0 ≤ B) (hb : ∀ i, Cube.l2 ν.toMeasure (Z i) ≤ B)
    (hp : Pressure ν P Y) (hc : Pressure ν (fun _ _ => 1) Y) :
    Pressure ν (fun i => P i - Z i) Y := by
  intro L
  obtain ⟨A,hA,ha⟩ := hp L
  obtain ⟨C,hC,hu⟩ := hc (2 • L)
  refine ⟨A + B * Real.sqrt C,add_pos_of_pos_of_nonneg hA
    (mul_nonneg hB (Real.sqrt_nonneg _)),?_⟩
  filter_upwards [ha,hu] with i hi hj
  let F (σ : Ω) := L (Y i σ)
  let E (σ : Ω) := Real.exp (2 * |F σ|)
  have hf : Continuous F := L.continuous.comp (hY i)
  have he : IsBoundedObservable E := .of_continuous (continuous_const.mul hf.abs).rexp
  have hsq (σ : Ω) : E σ ^ 2 = |(1:ℝ)| * Real.exp (2 * |(2 • L) (Y i σ)|) := by
    change Real.exp (2 * |L (Y i σ)|) ^ 2 = |(1:ℝ)| * Real.exp (2 * |2 • L (Y i σ)|)
    rw [two_smul,← two_mul,abs_mul,abs_of_pos (show 0 < (2:ℝ) from zero_lt_two),abs_one,one_mul,
      sq,← Real.exp_add,two_mul (2 * |L (Y i σ)|)]
  have hl : Cube.l2 ν.toMeasure E ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt ((integral_congr_ae (.of_forall hsq)).trans_le hj)
  have hZ' : (∫ σ, |Z i σ| * E σ ∂ν.toMeasure) ≤ B * Real.sqrt C := by
    refine le_trans ?_ (mul_le_mul (hb i) hl (Real.sqrt_nonneg _) hB)
    refine Eq.trans_le (integral_congr_ae ?_) (product_bound (bounded_memLp (hZ i) ν)
      (bounded_memLp he ν))
    exact .of_forall fun σ => by
      change |Z i σ| * E σ = |Z i σ * E σ|
      rw [abs_mul,abs_of_pos (show 0 < E σ from Real.exp_pos _)]
  have hp' := integrable_pressure ν (hP i) hf
  have hz' := integrable_pressure ν (hZ i) hf
  refine le_trans ?_ (add_le_add hi hZ')
  change _ ≤ (∫ σ, |P i σ| * E σ ∂ν.toMeasure) + ∫ σ, |Z i σ| * E σ ∂ν.toMeasure
  rw [← integral_add (f := fun σ => |P i σ| * E σ) (g := fun σ => |Z i σ| * E σ) hp' hz']
  refine integral_mono (integrable_pressure ν ((hP i).sub (hZ i)) hf) (hp'.add hz') ?_
  intro σ
  change |P i σ - Z i σ| * E σ ≤ |P i σ| * E σ + |Z i σ| * E σ
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le

/-- Only the residual moments of the fitted vector need to vanish.
The square cost of the fit then controls every noisy Borel report. -/
theorem smoothing (hP : ∀ i, IsBoundedObservable (P i)) (hY : ∀ i, Continuous (Y i))
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hB : 0 ≤ B)
    (hb : ∀ i, Cube.l2 ν.toMeasure (Z i) ≤ B)
    (hp : Pressure ν P Y) (hc : Pressure ν (fun _ _ => 1) Y)
    (hz : Powers ν (fun i => P i - Z i) Y)
    {noise : ProbabilityMeasure ℝ} (hn : noise.toMeasure ≪ volume) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
      |∫ σ, P i σ * smooth noise w (Y i σ) ∂ν.toMeasure| ≤
        B * Cube.l2 ν.toMeasure (smooth noise w ∘ Y i) + ε := by
  have hv := hz.smoothed_zero (residual hP hY hZ hB hb hp hc)
    (fun k => (hP k).sub (hZ k)) hY hn he
  filter_upwards [hv] with i hi w hw
  let H := smooth noise w ∘ Y i
  have hh : IsBoundedObservable H :=
    ⟨(smooth_test noise hw).1.comp (hY i).measurable,1,fun _ => (smooth_test noise hw).2 _⟩
  have hs : |∫ σ, Z i σ * H σ ∂ν.toMeasure| ≤ B * Cube.l2 ν.toMeasure H :=
    abs_integral_le_integral_abs.trans
      ((product_bound (bounded_memLp (hZ i) ν) (bounded_memLp hh ν)).trans
        (mul_le_mul_of_nonneg_right (hb i) (Real.sqrt_nonneg _)))
  have ht : |(∫ σ, P i σ * H σ ∂ν.toMeasure) - ∫ σ, Z i σ * H σ ∂ν.toMeasure| ≤ ε := by
    rw [← integral_sub (((hP i).mul hh).integrable ν) (((hZ i).mul hh).integrable ν)]
    simpa only [Pi.sub_apply,sub_mul,H,Function.comp_apply] using hi w hw
  exact ((abs_sub_abs_le_abs_sub ..).trans ht |> sub_le_iff_le_add.mp).trans
    ((add_le_add_right hs ε).trans_eq (add_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
end

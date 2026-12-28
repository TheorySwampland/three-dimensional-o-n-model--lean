module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Real
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Weight

/-!
# Exponential moments of a spin signal in a depleted graph

All couplings and all fields are multiplied by squared radii at most
one. The even moments of a signal with nonnegative weights are bounded
by powers of its variance at full radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior)
open NonGaussian.Bridge (vacuum)
open NonGaussian.Bridge.Prediction (coord density density_cont density_pos integral_density)
open NonGaussian.Bridge.Chain (variance variance_nonneg family family_mono)
open NonGaussian.Bridge.Chain.Projection (profile moments power_le coeff_eq)
open NonGaussian.Bridge.Chain.Lattice (variance_window variance_smul)
open scoped Topology InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)
  {q w : I → ℝ}

/-- A weighted sum of one spin component. -/
def signal (f : I → ℝ) (c : Fin 2) (σ : I → Spin 2) : ℝ := ∑ i, f i * coord c i σ

theorem signal_cont (f : I → ℝ) (c : Fin 2) : Continuous (signal f c) := by
  unfold signal coord
  fun_prop

theorem compact_integrable {F : (I → Spin 2) → ℝ} (hF : Continuous F) :
    Integrable F (prior I 2) := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Fintype I] in
theorem density_continuous (q : I → ℝ) : Continuous (density g q) :=
  (density_cont g).comp (continuous_const.prodMk continuous_id)

variable [DecidableEq I]

/-- The even Taylor polynomial at any radii. -/
private theorem polynomial_le (hw : 0 ≤ w) (hq : q ≤ 1) (N : ℕ) :
    (∫ σ, density g q σ * ∑ k ∈ Finset.range N,
        signal (profile w q) 0 σ ^ (2 * k) / (2 * k).factorial ∂prior I 2) ≤
      vacuum g q * Real.exp (variance g w 1 / 4) := by
  have hv := NonGaussian.Bridge.vacuum_pos g q
  have hterm (k : ℕ) : (∫ σ, density g q σ *
      (signal (profile w q) 0 σ ^ (2 * k) / (2 * k).factorial) ∂prior I 2) =
      vacuum g q * (family g w k q / ((4 : ℝ) ^ k * k.factorial)) := by
    rw [← coeff_eq, NonGaussian.LeeYang.momentCoeff, moments, mean,
      NonGaussian.Bridge.Chain.Projection.LY.partition_eq]
    have he : (∫ σ, density g q σ *
        (signal (profile w q) 0 σ ^ (2 * k) / (2 * k).factorial) ∂prior I 2) =
        (∫ σ, signal (profile w q) 0 σ ^ (2 * k) *
          Real.exp (NonGaussian.Bridge.Chain.Projection.LY.energy g q σ) ∂prior I 2) /
            (2 * k).factorial := by
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change Real.exp (NonGaussian.Bridge.Chain.Projection.LY.energy g q σ) * _ =
        _ * Real.exp (NonGaussian.Bridge.Chain.Projection.LY.energy g q σ) / _
      ring
    rw [he]
    change _ = vacuum g q * ((∫ σ, signal (profile w q) 0 σ ^ (2 * k) *
      Real.exp (NonGaussian.Bridge.Chain.Projection.LY.energy g q σ) ∂prior I 2) / vacuum g q / _)
    field_simp
  have hi (k : ℕ) : Integrable (fun σ => density g q σ *
      (signal (profile w q) 0 σ ^ (2 * k) / (2 * k).factorial)) (prior I 2) :=
    compact_integrable ((density_continuous g q).mul
      (((signal_cont _ 0).pow _).div_const _))
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hi k]
  simp only [hterm]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hv.le
  have hV : 0 ≤ variance g w 1 / 4 := div_nonneg (variance_nonneg g hw 1) (by norm_num)
  refine (Finset.sum_le_sum fun k _ => ?_).trans (Real.sum_le_exp_of_nonneg hV N)
  have hp := (family_mono g hw k hq).trans (power_le g hw k)
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_right hp (by positivity)

/-- A nonnegative signal along the first component. -/
theorem cosh_first (hw : 0 ≤ w) (hq : q ≤ 1) :
    (∫ σ, density g q σ * Real.cosh (signal (profile w q) 0 σ) ∂prior I 2) ≤
      vacuum g q * Real.exp (variance g w 1 / 4) := by
  let X := signal (profile w q) 0
  let S (N : ℕ) (σ : I → Spin 2) := ∑ k ∈ Finset.range N, X σ ^ (2 * k) / (2 * k).factorial
  have hX : Continuous X := signal_cont _ 0
  have hs (σ) : HasSum (fun k : ℕ => X σ ^ (2 * k) / (2 * k).factorial) (Real.cosh (X σ)) :=
    Real.hasSum_cosh _
  have hn (σ) (k : ℕ) : 0 ≤ X σ ^ (2 * k) / (2 * k).factorial :=
    div_nonneg (by rw [pow_mul]; positivity) (by positivity)
  have hd := density_continuous g q
  have ht : Tendsto (fun N => ∫ σ, density g q σ * S N σ ∂prior I 2) atTop
      (𝓝 (∫ σ, density g q σ * Real.cosh (X σ) ∂prior I 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun σ => density g q σ * Real.cosh (X σ)) (fun N => ?_)
      (compact_integrable (hd.mul (Real.continuous_cosh.comp hX))) (fun N => ?_) ?_
    · exact (hd.mul (continuous_finsetSum _ fun k _ =>
        (hX.pow _).div_const _)).aestronglyMeasurable
    · refine .of_forall fun σ => ?_
      rw [norm_mul, Real.norm_of_nonneg (density_pos g q σ).le,
        Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hn σ k)]
      exact mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun k _ => hn σ k) (hs σ))
        (density_pos g q σ).le
    · exact .of_forall fun σ => (hs σ).tendsto_sum_nat.const_mul _
  exact le_of_tendsto' ht fun N => polynomial_le g hw hq N

/-- Exchange of the two components. -/
private def exchange : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

theorem cosh_component (hw : 0 ≤ w) (hq : q ≤ 1) (c : Fin 2) :
    (∫ σ, density g q σ * Real.cosh (signal (profile w q) c σ) ∂prior I 2) ≤
      vacuum g q * Real.exp (variance g w 1 / 4) := by
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · exact cosh_first g hw hq
  let T : (I → Spin 2) ≃ₜ (I → Spin 2) := Homeomorph.piCongrRight fun _ => rotateSpin exchange
  have hT : MeasurePreserving T (prior I 2) (prior I 2) :=
    measurePreserving_pi (fun _ : I => sphereLaw 2) (fun _ => sphereLaw 2)
      (f := fun _ => rotateSpin exchange) fun _ => rotateSpin_measurePreserving exchange
  refine le_trans (le_of_eq ?_) (cosh_first g hw hq)
  rw [← hT.integral_comp T.measurableEmbedding fun σ =>
    density g q σ * Real.cosh (signal (profile w q) 0 σ)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hv (i : I) : (T σ i).val = exchange (σ i).val := rfl
  have hp : signal (profile w q) 0 (T σ) = signal (profile w q) 1 σ := by
    refine Finset.sum_congr rfl fun i _ => congrArg (profile w q i * ·) ?_
    change (exchange (σ i).val) 0 = (σ i).val 1
    exact congrArg (σ i).val (by decide : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1)
  have he : density g q (T σ) = density g q σ := by
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    rw [hv, hv, exchange.inner_map_map]
  dsimp only
  rw [hp, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Product
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# A real Fourier comparison on the interface

Positive focusing kernels converge to integration against the pinned
marginal. The bound needed for dominated convergence uses only the
supremum norm of the original continuous weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory Filter
open scoped Topology

variable {V : Type} [Fintype V] {A B C D : Reading V}

def normalizer (S : Finset V) (n : ℕ) : ℝ :=
  ∫ z, Twist.kernel S 1 n z ∂XY.product V

theorem normalizer_pos (S : Finset V) (n : ℕ) : 0 < normalizer S n :=
  Twist.kernel_integral_pos _ _ _

theorem normalizer_eq (S : Finset V) (a : Angles V) (n : ℕ) :
    normalizer S n = ∫ z, Twist.kernel S a n z ∂XY.product V := by
  refine Eq.trans ?_ (integral_mul_left_eq_self (Twist.kernel S a n) a (μ := XY.product V))
  refine integral_congr_ae (.of_forall fun z => Finset.prod_congr rfl fun i _ => ?_)
  simp only [Pi.one_apply, Pi.mul_apply, div_one, mul_comm (a i) (z i), mul_div_cancel_right]

private theorem norm_average (S : Finset V) (n : ℕ) (a : Angles V) (f : C(Angles V,ℝ)) :
    ‖(∫ z, Twist.kernel S a n z * f z ∂XY.product V) / normalizer S n‖ ≤ ‖f‖ := by
  rw [norm_div, Real.norm_eq_abs (normalizer S n), abs_of_pos (normalizer_pos S n),
    div_le_iff₀ (normalizer_pos S n)]
  have hi : Integrable (fun z => Twist.kernel S a n z * ‖f‖) (XY.product V) :=
    ((Twist.continuous_kernel S a n).mul_const _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine (norm_integral_le_of_norm_le hi (.of_forall fun z => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs (Twist.kernel S a n z), abs_of_pos (Twist.kernel_pos _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z) (Twist.kernel_pos _ _ _ _).le
  · rw [integral_mul_const, normalizer_eq S a, mul_comm]

variable [DecidableEq V]

def join (S : Finset V) (A B : Reading V) : ℝ :=
  ∫ a, Twist.pinned S A a * B a ∂XY.product V

theorem tendsto_focus (S : Finset V) (hA : Continuous A) (hB : Continuous B) :
    Tendsto (fun n => mix hA hB (focus S n) / normalizer S n) atTop (𝓝 (join S A B)) := by
  let f : C(Angles V,ℝ) := ⟨A,hA⟩
  let K (n : ℕ) (a : Angles V) :=
    (∫ z, Twist.kernel S a n z * A z ∂XY.product V) / normalizer S n
  have hc (n) : Continuous (K n) := by
    have hi : Continuous (fun a => ∫ z, Twist.kernel S a n z * A z ∂XY.product V) := by
      apply continuousOn_univ.mp
      apply continuousOn_integral_of_compact_support isCompact_univ _ (fun _ z _ hz =>
        (hz (Set.mem_univ z)).elim)
      have hh := ((focus S n).continuous.comp (continuous_snd.prodMk continuous_fst)).mul
        (hA.comp continuous_snd)
      simpa only [Function.comp_def, focus_apply] using! hh.continuousOn (s := Set.univ ×ˢ Set.univ)
    exact hi.div_const _
  have he (n) : mix hA hB (focus S n) / normalizer S n =
      ∫ a, K n a * B a ∂XY.product V := by
    change (∫ p, focus S n p * (A p.1 * B p.2) ∂(XY.product V).prod (XY.product V)) / _ = _
    rw [integral_prod_symm _ (integrable_joint hA hB _), ← integral_div]
    simp only [focus_apply, ← mul_assoc, integral_mul_const, K, div_mul_eq_mul_div]
  simp only [he]
  refine tendsto_integral_of_dominated_convergence (fun a => ‖f‖ * ‖B a‖)
    (fun n => ((hc n).mul hB).aestronglyMeasurable)
    ((hB.norm.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_average S n a f) (norm_nonneg _)
  · have hl : Tendsto (fun n => K n a) atTop (𝓝 (Twist.pinned S A a)) := by
      simp only [K, normalizer_eq S a]
      exact Twist.tendsto_kernel S a hA
    exact hl.mul_const _

theorem join_le {k : ℝ} (S : Finset V) (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (ha : EvenReading A) (hc : EvenReading C)
    (h : ∀ q, LocalCharge S q → |fourier A q * fourier B q| ≤ k * (fourier C q * fourier D q)) :
    |join S A B| ≤ k * join S C D := by
  refine le_of_tendsto_of_tendsto' (tendsto_focus S hA hB).abs
    ((tendsto_focus S hC hD).const_mul k) (fun n => ?_)
  rw [abs_div, abs_of_pos (normalizer_pos S n), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (normalizer_pos S n).le
  exact compare_focus (M := mix hA hB) (N := k • mix hC hD) S
    (fun q hq => by simpa only [mix_wave hA hB ha, LinearMap.smul_apply, mix_wave hC hD hc,
      smul_eq_mul] using h q hq) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end

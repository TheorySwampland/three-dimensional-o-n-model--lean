module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Hankel.Delta
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Hankel.Pointwise
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.SignedMoment
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Even finite differences of a bounded Hankel sequence are estimated
by integrating the corresponding polynomial on the signed moment
interval. The only measure constant is its total mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory
open StatisticalMechanics.Stiffness.Isotropy (HankelForm exists_signed_moments)

theorem hankel_difference {f : ℕ → ℝ} {C : ℝ} (hf : HankelForm f)
    (hb : ∀ n, |f n| ≤ C) (L h N k : ℕ) :
    |(delta (2*h)^N) f (2*(N*L+k))| ≤ C * ((h:ℝ)/(L+1))^N := by
  obtain ⟨μ,hm⟩ := exists_signed_moments hf ⟨C,hb⟩
  let X (t : Set.Icc (0:ℝ) 1) := 2*(t:ℝ)-1
  have hX : Continuous X :=
    (continuous_const.mul continuous_subtypeVal).sub continuous_const
  have hi (n i : ℕ) : Integrable (fun t => X t^i*(1-X t^(2*h))^n) μ.toMeasure :=
    ((hX.pow i).mul ((continuous_const.sub (hX.pow (2*h))).pow n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hs (n i : ℕ) :
      (delta (2*h)^n) f i = ∫ t, X t^i*(1-X t^(2*h))^n ∂μ.toMeasure := by
    induction n generalizing i with
    | zero => simpa only [pow_zero,one_apply_eq_self,mul_one,X] using (hm i).symm
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,delta_apply,ih,ih,
        ← integral_sub (hi n i) (hi n (i+2*h))]
      apply integral_congr_ae
      exact .of_forall fun t => by
        dsimp only
        rw [pow_add (X t) i,pow_succ']
        ring
  have hmass : μ.toMeasure.real Set.univ = f 0 := by
    simpa only [pow_zero,integral_const,smul_eq_mul,mul_one] using hm 0
  have hu (t : Set.Icc (0:ℝ) 1) : |X t| ≤ 1 := by
    have ht := t.property
    rw [abs_le]
    exact ⟨by dsimp only [X]; linarith only [ht.1],by dsimp only [X]; linarith only [ht.2]⟩
  rw [hs]
  calc
    _ ≤ ∫ t, |X t^(2*(N*L+k))*(1-X t^(2*h))^N| ∂μ.toMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : Set.Icc (0:ℝ) 1, ((h:ℝ)/(L+1))^N ∂μ.toMeasure :=
      integral_mono (hi _ _).abs (integrable_const _) fun t =>
        signed_difference_pointwise (hu t) L h N k
    _ = f 0 * ((h:ℝ)/(L+1))^N := by rw [integral_const,smul_eq_mul,hmass]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb 0)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end

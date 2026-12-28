module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Clock
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Absolutely continuous motion from a fixed base point. Scalar tests
suffice for comparing an arbitrary Banach-valued polynomial path with
an integral trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Integrate the difference of two velocities. The reference is given
only through an integrable velocity. -/
theorem norm_sub_integral_le [CompleteSpace T] {f f' g : ℝ → T} {m : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hm : IntervalIntegrable m volume 0 1)
    (hd : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) 1 → HasDerivAt f (f' u) u ∧ ‖f' u - g u‖ ≤ m u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t - f 0 - (∫ u in (0 : ℝ)..t, g u)‖ ≤ ∫ u in (0 : ℝ)..t, m u := by
  obtain ⟨L, hL, hx⟩ := exists_dual_vector'' ℝ (f t - f 0 - (∫ u in (0 : ℝ)..t, g u))
  have hs : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  have hac := L.lipschitzWith.comp_absolutelyContinuousOnInterval (hf.mono hs)
  have hi := hg.mono_set hs
  have hi' : IntervalIntegrable (fun u => L (g u)) volume 0 t :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have hb : ∀ᵐ u ∂volume.restrict (Icc 0 t), deriv (L ∘ f) u - L (g u) ≤ m u := by
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with u hu hu'
    obtain ⟨hu₁, hu₂⟩ := hu ⟨hu'.1, hu'.2.trans ht.2⟩
    rw [(L.hasFDerivAt.comp_hasDerivAt u hu₁).deriv, ← map_sub]
    exact (le_abs_self _).trans ((L.le_of_opNorm_le_of_le hL hu₂).trans_eq (one_mul _))
  have hi'' := intervalIntegral.integral_mono_ae_restrict ht.1
    (hac.intervalIntegrable_deriv.sub hi') (hm.mono_set hs) hb
  rw [intervalIntegral.integral_sub hac.intervalIntegrable_deriv hi', hac.integral_deriv_eq_sub,
    L.intervalIntegral_comp_comm hi, Function.comp_apply, Function.comp_apply, ← map_sub, ← map_sub,
    hx] at hi''
  exact hi''

/-- The chosen representative of the velocity may be changed on a null set. -/
structure Travel (v v' : ℝ → E) : Prop where
  start : v 0 = 0
  ac : AbsolutelyContinuousOnInterval v 0 1
  velocity : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) 1 → HasDerivAt v (v' u) u
  integrable : IntervalIntegrable v' volume 0 1

namespace Travel

def length (v' : ℝ → E) : ℝ := ∫ u in (0 : ℝ)..1, ‖v' u‖

variable {v v' : ℝ → E}

omit [NormedSpace ℝ E] in
theorem nonneg (v' : ℝ → E) : 0 ≤ length v' :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem continuous (h : Travel v v') : ContinuousOn v (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using h.ac.continuousOn

theorem bound [CompleteSpace E] (h : Travel v v') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖v t‖ ≤ length v' := by
  have hi := norm_sub_integral_le (g := fun _ => (0 : E)) (f' := v') h.ac
    intervalIntegrable_const h.integrable.norm
    (h.velocity.mono fun _ hu hu' => ⟨hu hu', by simp⟩) ht
  rw [h.start, sub_zero, intervalIntegral.integral_zero, sub_zero] at hi
  exact hi.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun t => norm_nonneg (v' t)) h.integrable.norm)

theorem clock (h : Travel v v') {C : ℝ} (hc : 0 < C) (hs : 16 * C * length v' < 1) :
    Clock (fun u => ‖v' u‖) (16 * C) :=
  ⟨mul_pos (by norm_num) hc, fun _ => norm_nonneg _, h.integrable.norm, hs⟩

end Travel
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end

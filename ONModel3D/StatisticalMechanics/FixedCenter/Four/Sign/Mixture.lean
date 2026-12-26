module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Conditional
import Mathlib.Tactic

/-! The amplitude law and its FKG comparison between the signed one-point
and two-point functions, the last step of center/column.md (2). -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor

open MeasureTheory LeeYang QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AmplitudeGrid (association)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] (S : Rotor V E)
  {f g : (V → I) → ℝ}

abbrev priorAmp (V : Type) [Fintype V] := Measure.pi fun _ : V => splitTwo.prior

def mix (f : (V → I) → ℝ) : ℝ :=
  (∫ w, f w * S.ampMass w ∂priorAmp V) / partition S.action

theorem normalizer : ∫ w, S.ampMass w ∂priorAmp V = partition S.action := by
  have h := (Large.Plane.density_graph (u := S.u) (v := S.v) S.bond S.field).integral_one
  simp only [one_mul] at h
  exact h.symm

theorem mix_atAmp {F : (V → Coords) → ℝ} (hF : Continuous F) :
    S.mix (S.atAmp F) = mean S.action (fun η => F (splitTwo.coord ∘ η)) := by
  have h := (Large.Plane.density_graph (u := S.u) (v := S.v) S.bond S.field).integral_conditional hF
  simp only [one_mul, mul_comm (Real.exp _)] at h
  exact congrArg (· / partition S.action) h.symm

theorem mix_integrable (hf : Continuous f) :
    Integrable (fun w => f w * S.ampMass w) (priorAmp V) :=
  (hf.mul S.continuous_ampMass).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mix_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ w, f w ≤ g w) :
    S.mix f ≤ S.mix g :=
  div_le_div_of_nonneg_right (integral_mono (S.mix_integrable hf) (S.mix_integrable hg)
    fun w => mul_le_mul_of_nonneg_right (h w) (S.ampMass_pos w).le)
    (LeeYang.partition_pos S.continuous_action).le

theorem mix_add (hf : Continuous f) (hg : Continuous g) :
    S.mix (fun w => f w + g w) = S.mix f + S.mix g := by
  simp only [mix, add_mul, integral_add (S.mix_integrable hf) (S.mix_integrable hg), add_div]

theorem mix_mul (r : ℝ) (f : (V → I) → ℝ) :
    S.mix (fun w => r * f w) = r * S.mix f := by
  simp only [mix, mul_assoc, integral_const_mul, mul_div_assoc]

theorem mix_const (r : ℝ) : S.mix (fun _ => r) = r := by
  rw [mix, integral_const_mul, normalizer, mul_div_cancel_right₀ _ (LeeYang.partition_pos S.continuous_action).ne']

theorem mix_sum (f : V → (V → I) → ℝ) (hf : ∀ i, Continuous (f i)) :
    S.mix (fun w => ∑ i, f i w) = ∑ i, S.mix (f i) := by
  simp only [mix, Finset.sum_mul, integral_finsetSum _ (fun i _ => S.mix_integrable (hf i)),
    Finset.sum_div]

theorem mix_price (R K : ℝ) (hf : Continuous f) (hg : Continuous g) :
    S.mix (fun w => price R K (f w) (g w)) = price R K (S.mix f) (S.mix g) := by
  unfold price
  have h1 : Continuous fun w => 8 * (K + 1) ^ 2 * (Real.exp (-K) + f w) :=
    continuous_const.mul (continuous_const.add hf)
  have h2 : Continuous fun w => 32 * Real.exp (-K) * (K + 1) * g w := continuous_const.mul hg
  rw [mix_mul, mix_add _ h1 h2,
    mix_mul, mix_add _ continuous_const hf, mix_const, mix_mul]

theorem mix_P (i : V) :
    S.mix (S.P i) = mean S.action (fun η => (η i).val 0) := S.mix_atAmp (continuous_spin i)

theorem mix_Q (i k : V) :
    S.mix (S.Q i k) = mean S.action (fun η => (η i).val 0 * (η k).val 0) := by
  rw [Q, mix_atAmp _ (continuous_left _ _)]
  simp [splitTwo, left, twoCoord, pair]

theorem mix_moment (R : ℝ) (c : V → ℝ) :
    S.mix (S.moment R c) = mean S.action (fun η => tail R (projection c 0 η)) :=
  S.mix_atAmp ((continuous_tail R).comp (continuous_linear c))

theorem continuous_P (i : V) : Continuous (S.P i) := S.continuous_atAmp (continuous_spin _)

theorem continuous_Q (i k : V) : Continuous (S.Q i k) := S.continuous_atAmp (continuous_left _ _)

theorem positive (i j : V) :
    S.mix (S.P i) * S.mix (S.Q i j) ≤ S.mix (fun w => S.P i w * S.Q i j w) := by
  have hb := S.network.mass_partition signs signs
  have h := association splitTwo.prior S.continuous_ampMass (S.continuous_P i)
    (S.continuous_Q i j) (fun w => (S.ampMass_pos w).le) hb.lattice
    (S.monotone_P i) (S.monotone_Q i j)
  have hn := LeeYang.partition_pos S.continuous_action
  unfold mix
  rw [div_mul_div_comm]
  refine (div_le_div_of_nonneg_right h (mul_self_nonneg _)).trans_eq ?_
  change (∫ w, S.ampMass w ∂priorAmp V) * _ / _ = _
  rw [normalizer, mul_div_mul_left _ _ hn.ne']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Rotor

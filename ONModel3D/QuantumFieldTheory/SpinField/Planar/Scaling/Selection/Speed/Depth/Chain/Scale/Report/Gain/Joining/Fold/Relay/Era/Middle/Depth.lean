module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Gap
import Mathlib.Tactic.Positivity

/-! Choose the starting radius in an enlarged domain while reserving a fixed fraction of the original depth for the measured arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network Lag
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j i K n : ℕ} {v : ℤ}


def delay (J j : ℕ) (v : ℤ) := J-(j+v).toNat

theorem broad (F : Flow.Frame κ) (C K : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, j + 4*i ≤ 4*(C*j) →
      F.ratio.val * ((C*j:ℕ):ℝ)^K < (Lag.Axis.scale F i (C*j)).val := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (K*4) F.period_gt
  let a := F.ratio.val*(C:ℝ)^K
  filter_upwards [(ht.const_mul (a^4)).eventually_lt_const
    (by simp : a^4*0 < 1)] with j hj i hi
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos F.period_pos _),one_mul,pow_mul,← mul_pow] at hj
  have hu : F.period^j ≤ (Lag.Axis.scale F i (C*j)).val^4 := by
    rw [Band.scale_div,div_pow,le_div_iff₀ (pow_pos (pow_pos F.period_pos _) _),
      ← pow_mul,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ F.period_gt.le (by omega)
  rw [Nat.cast_mul,mul_pow,← mul_assoc]
  exact lt_of_pow_lt_pow_left₀ 4 (Lag.Axis.scale F i (C*j)).property.le (hj.trans_le hu)

theorem fit (hC : 2 ≤ C) (hv : 2*v.natAbs ≤ j) :
    (j+v).toNat ≤ C*j ∧ j + 2*delay (C*j) j v ≤ 2*(C*j) := by
  have hj := Nat.mul_le_mul_right j hC
  unfold delay
  omega

theorem space (F : Flow.Frame κ) (K : ℕ) (hC : 2 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ v : ℤ, 2*v.natAbs ≤ j →
      ∃ n, Band.Cut F K (C*j) (delay (C*j) j v) n ∧ Band.span F * j ≤ n := by
  filter_upwards [broad F C K,eventually_ge_atTop 1] with j hw hj v hv
  let i := delay (C*j) j v
  have hi : j+2*i ≤ 2*(C*j) := (fit hC hv).2
  have hh : 1 ≤ C*j := Nat.mul_pos (by omega) hj
  have h₁ := hw i (by omega)
  have hp : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le
  obtain ⟨n,h⟩ := Band.covered hh
    (Band.live_of_scale hh ((le_mul_of_one_le_left (by positivity) hp).trans h₁.le))
  have he : ¬ j+4*(i+n*F.long) ≤ 4*(C*j) :=
    fun hh' => (hw _ hh').not_ge h.stop.le
  refine ⟨n,h,?_⟩
  have hn : j ≤ 4*(n*F.long) := by omega
  rw [Band.span,inv_mul_le_iff₀ (mul_pos (by norm_num)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero F.long_pos))),mul_assoc,mul_comm (F.long:ℝ)]
  exact_mod_cast hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end

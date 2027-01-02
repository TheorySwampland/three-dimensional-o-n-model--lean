module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Restored
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The retained pieces of the exterior can be restored separately. Count the pieces against half a unit of exponential accuracy and retain the other half for the depth limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Asymptotics Finset Meet Network
open Relay.Era (recent)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {f g u : ℕ → κ → ℕ → ℝ} {m k q j M₂ : ℕ} {v : ℤ}
    {δ A H L W : ℝ} {w : ℕ → ℝ} {l : Filter ℕ}

theorem disturbance (hd : 0 ≤ δ) (ha : 0 ≤ A) (hq : q ≤ k)
    (he : ∀ i < m, ∀ c r, r ≤ k → |f i c r - g i c r| ≤ δ)
    (hb : ∀ i < m, ∀ c r, r ≤ k → |u (i+1) c r| ≤ A) :
    |recent f u m q - recent g u m q| ≤
      ((k:ℝ)+1) * (m * (Fintype.card κ * (δ*A))) := by
  unfold recent
  simp only [← sum_sub_distrib,← sub_mul]
  have hp (r : ℕ) (hr : r ∈ range (q+1)) (i : ℕ) (hi : i ∈ range m) (c : κ) :
      |(f i c r-g i c r) * u (i+1) c (q-r)| ≤ δ*A := by
    rw [abs_mul]
    exact mul_le_mul (he i (mem_range.mp hi) c r ((mem_range_succ_iff.mp hr).trans hq))
      (hb i (mem_range.mp hi) c _ ((Nat.sub_le ..).trans hq)) (abs_nonneg _) hd
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r hr =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => hp r hr i hi c))).trans ?_)
  simp only [sum_const,card_univ,card_range,nsmul_eq_mul,Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hq) le_rfl) (by positivity)

def rate (F : Flow.Frame κ) (H L : ℝ) := 3*log F.period*L + (H+7)

theorem price_change (hv : (v.natAbs:ℝ) ≤ L*W)
    (hm : (m:ℝ) ≤ Lag.Band.span F*j) (hM : 1 ≤ M₂) (k : ℕ) :
    |((F.period^v)^3)⁻¹| * (((k:ℝ)+1) * (m * (Fintype.card κ *
      (exp (-(M₂:ℝ)*j) * (2*exp ((H+7)*W)))))) ≤
      4*((k:ℝ)+1)*Fintype.card κ * exp (rate F H L * W - 1/2*j) := by
  have ht := Relay.Era.Middle.limit hm
  have hn : (m:ℝ) ≤ j := Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero F.long_pos)).trans (by omega))
  have hm' : (m:ℝ) ≤ 2*exp (1/2*j) := by
    linarith only [hn,Real.add_one_le_exp (1/2*(j:ℝ))]
  have hδ : exp (-(M₂:ℝ)*j) ≤ exp (-1*j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (Nat.one_le_cast.mpr hM)) (Nat.cast_nonneg _))
  have hi := Relay.Era.Middle.inverse F hv
  calc
    _ ≤ exp ((3*log F.period*L)*W) * (((k:ℝ)+1) * ((2*exp (1/2*j)) * (Fintype.card κ *
        (exp (-1*j) * (2*exp ((H+7)*W)))))) := by gcongr
    _ = _ := by
      rw [show rate F H L * W - 1/2*j = 3*log F.period*L*W + 1/2*j + -1*j + (H+7)*W by
        unfold rate; ring]
      simp only [Real.exp_add]
      ring

theorem absorbed (hw : PositiveScale l w) (F : Flow.Frame κ) (H L : ℝ) (k M : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      w s^(M+1) + 4*((k:ℝ)+1)*Fintype.card κ *
        exp (rate F H L * window w s - 1/2*depth w D s) ≤ w s^M := by
  filter_upwards [hw.gain (by norm_num : (0:ℝ) < 1/2) (rate F H L) (M+1)] with D hD
  have h := (isBigO_refl (fun s => w s^(M+1)) l).add
    (hD.const_mul_left (4*((k:ℝ)+1)*Fintype.card κ))
  filter_upwards [Relay.Era.Window.absorb hw h] with s hs
  exact (Real.le_norm_self _).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end

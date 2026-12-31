module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Rate

/-! The annulus, layer reserve, clipping error and finite-law transfer all fit the same geometric rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Joining.Transport (rate gain_rate rate_le rate_pos level_pos exp_radius)

variable {b W T H U L : ℝ}

private theorem price_rate (hb : 1 < b) (hc : 0 < c)
    (hW : 0 ≤ W) (hw : 24*log b ≤ c*W) (κ C : ℝ) (j : ℕ) :
    price κ c C (Joining.Transport.radius W j) ≤ (2*loss κ (box 0)*Real.sqrt C)*rate b 2 j := by
  have hlog := Real.log_pos hb
  have he := exp_radius (m := 2) (zero_lt_one.trans hb) (half_pos hc) hW
    (by push_cast; linarith only [hw,hlog]) j
  have hl := loss_nonneg κ (box 0)
  unfold price
  rw [← mul_assoc,← mul_assoc 2]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem cost_rate (hb : 1 < b) (hd : 0 < d) (hc : 0 < c)
    (hD : 0 ≤ D) (hdD : 60*log b ≤ d*D) (hW : 0 ≤ W) (hw : 24*log b ≤ c*W)
    (hT : 0 < T) (hH : 0 < H) (hU : 0 < U) (hL : 0 < L) (κ C : ℝ) :
    ∃ K > (0:ℝ), ∀ j : ℕ,
      cost κ c C d T (H*(b^3)^j) (U*rate b 12 j) (2*Joining.Transport.level b j) (L*rate b 32 j)
        (Joining.Transport.radius D j) (Joining.Transport.radius W j) ≤ K*rate b 2 j := by
  obtain ⟨K,hK,hk⟩ := volume hb hD
  obtain ⟨M,hM,hm⟩ := log_cost hb κ hW
  let P := 2*loss κ (box 0)*Real.sqrt C
  let A := 1+(Real.sqrt κ)⁻¹
  have hp := loss_nonneg κ (box 0)
  have hP : 0 ≤ P := by unfold P; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨P + (2*(A*(P+(T*H+2*(U*K))) + 2*(L*M+2*L*K)) + 2*(L*M)),by positivity,fun j => ?_⟩
  have hlog := Real.log_pos hb
  have h0 := zero_lt_one.trans hb
  have he := exp_radius (m := 15) h0 (by positivity : 0 < d/4) hD
    (by push_cast; linarith only [hdD]) j
  have ha := price_rate hb hc hW hw κ C j
  have ht := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (b^3)^j)).trans
    (gain_rate hb.le (by decide : 3+2 ≤ 15) j)
  have hn := hk j (Joining.Transport.radius D j) le_rfl 12 (by decide)
  have hx : ((box (Joining.Transport.radius D j)).card:ℝ)*(Joining.Transport.level b j*rate b 32 j) ≤ K*rate b 2 j :=
    (mul_le_mul_of_nonneg_left (gain_rate hb.le (by decide : 20+12 ≤ 32) j)
      (Nat.cast_nonneg _)).trans hn
  have hl := mul_le_mul_of_nonneg_left (hm j) hL.le
  have hg := mul_le_mul_of_nonneg_left ha hA.le
  have hf := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A*T*H)
  have hi := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ A*U)
  have hj := mul_le_mul_of_nonneg_left hx hL.le
  unfold cost
  change price κ c C _ + (2*(A*(_+_)+_) + _) ≤ _
  unfold P
  linarith only [ha,hg,hf,hi,hj,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Gradient

/-! A fixed root projection of the whole-box logarithm has a quantitative limit. It does not presuppose a stationary potential. -/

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

def Identifies (p : Letters A) (Y : Hilbert p) :=
  Tendsto (fun N => difference p 0 (whole p N)) atTop (𝓝 Y)

theorem identifies (hκ : 0 < κ) (hl : Lower p κ) (ha : Passage.Annular p c C)
    (hc : 0 < c) : ∃ Y : Hilbert p, Identifies p Y := by
  obtain ⟨X,hX⟩ := ha.limit hc hκ hl 0
  have hi : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  exact ⟨difference p 0 X,(((difference p 0).continuous.tendsto X).comp hX).congr
    fun N => inside_difference (positive hl hκ) hi N⟩

def price (κ c C : ℝ) (n : ℕ) := 2 * (loss κ (box 0) * Real.sqrt C * exp (-(c/2*n)))

theorem Identifies.price_bound {Y : Hilbert p} (h : Identifies p Y)
    (hκ : 0 < κ) (hl : Lower p κ) (ha : Passage.Annular p c C) (hC : 0 ≤ C)
    (hn : 4 ≤ n) :
    ‖Y - difference p 0 (whole p n)‖ ≤ price κ c C n := by
  have hi : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  have ht := (show Tendsto _ atTop (𝓝 Y) from h).sub_const (difference p 0 (whole p n))
  refine le_of_tendsto ht.norm ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  change ‖difference p 0 (whole p N) - difference p 0 (whole p n)‖ ≤ _
  rw [← inside_difference (positive hl hκ) hi,← inside_difference (positive hl hκ) hi,← map_sub]
  refine (difference_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have he := ha (m := 0) (by omega) hn hN
  have hL := loss_nonneg κ (box 0)
  refine le_of_sq_le_sq ((inside_stage_difference hκ hl (Nat.zero_le n) hN).trans
    ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_)) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hC,← Real.exp_natCast_mul]
  push_cast
  rw [show 2 * -(c/2*(n:ℝ)) = -(c*n) by ring,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end

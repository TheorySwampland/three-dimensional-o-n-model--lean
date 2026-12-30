module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Replace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The number of translates of a layer touching the root grows cubically.
The exponential budget therefore gives one bound for every probe. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {κ d : ℝ}

private theorem root_bound (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ {p : Letters A} (hh : Homogeneous p) {D : ℝ} {f : ∀ r, Word A r → ℝ},
      Decays p 2 d D f → ‖root hh f‖ ≤ C*D := by
  obtain ⟨C,hC,h⟩ := Decays.weighted hd
  refine ⟨8*C,by positivity,fun {p} hh {D f} hf => ?_⟩
  have hc (r : ℕ) : ((box (0+r)).card:ℝ) ≤ 8*(1+(r:ℝ))^3 := by
    rw [Nat.zero_add,box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,
      ← show (2:ℝ)^3 = 8 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only) 3
  refine le_of_tendsto (touch_summable hh hd le_rfl hf 0).hasSum.tendsto_sum_nat.norm
    (.of_forall fun N => ?_)
  rw [mul_assoc]
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_left (h hf N) (by norm_num))))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  obtain ⟨hm,hb⟩ := packet_bound hh f (by norm_num : 1 ≤ 2) r (box (0+r))
  rw [← mul_assoc]
  exact (Meet.Reading.Orbit.Moment.two_le le_rfl hm).trans
    (hb.trans (mul_le_mul_of_nonneg_right (hc r) lpNorm_nonneg))

theorem bound (hκ : 0 < κ) (hd : 0 < d) (j : Index A) :
    ∃ C > (0:ℝ), ∀ {p : Letters A} (_hp : Lower p κ) (hh : Homogeneous p)
      {D : ℝ} {f : ∀ r, Word A r → ℝ}, Decays p 2 d D f → |read hh j f| ≤ C*D := by
  obtain ⟨B,hB,h⟩ := root_bound (A := A) hd
  refine ⟨2*(Real.sqrt κ)⁻¹*B,by positivity,fun {p} hp hh {D f} hf => ?_⟩
  have he (a : A) : ‖replace a (root hh f)‖ ≤ (Real.sqrt κ)⁻¹*(B*D) := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr hκ)]
    exact (replace_bound hκ hp a _).trans (h hh hf)
  unfold read
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (LocalTest.word_le_one _ _)).trans ?_
  exact (norm_sub_le _ _).trans ((add_le_add (he _) (he _)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end

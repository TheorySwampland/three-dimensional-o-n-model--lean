module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Internal reversal acts by minus one on the full analytic sine
measure. Its series has no terms of even degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Mark (negative)
open Mark.Orbit (push pull polarity push_point)
open Finset


theorem multiplier_sign (e : ℝ) (k : ℕ) :
    (-1:ℝ)^k * multiplier e k = -multiplier e k := by
  rcases Nat.even_or_odd k with h|h
  · obtain ⟨n,rfl⟩ := h
    rw [multiplier,Initial.phase,← two_mul,pow_mul Complex.I,Complex.I_sq]
    have him : ((-1:ℂ)^n).im = 0 := by
      simpa only [Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one] using
        Complex.ofReal_im ((-1:ℝ)^n)
    simp [him]
  rw [h.neg_one_pow,neg_one_mul]

namespace Kit

variable (t : Kit F u Δ η)

theorem moment_negative (i : Fin 2) (L : Table.Map (Local F u)) (d : ℝ) (k : ℕ) :
    t.momentAt i d (pull negative L) k = (-1:ℝ)^k * t.momentAt i d L k := by
  rw [momentAt,momentAt,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := Initial.Orbit.reading negative t.layout η d L c (channels (t.leg i)) x
  have hs : ∏ j, negative.sign (c j) = (-1:ℝ)^k := by
    change (∏ _j : Fin k, (-1:ℝ)) = _
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [hs] at he
  exact he

theorem mode_negative (i : Fin 2) (e : Freq) {d : ℝ} (hd : |d-Δ| ≤ t.σ) :
    push negative (t.mode i e d) = -(t.mode i e d) := by
  apply N.ext
  intro L
  rw [Mark.Orbit.eval_push,map_neg,_root_.neg_apply]
  have hs := (t.exists_mode i e).choose_spec.2 d hd
  refine (hs (pull negative L)).unique ((hs L).neg.congr_fun ?_)
  intro k
  rw [moment_negative]
  linear_combination (t.momentAt i d L k / (k.factorial:ℝ)) * multiplier_sign e.val k

end Kit
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

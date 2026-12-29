module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Rate.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the local affine estimates over both shoulders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

namespace Read

open Tent Crown
variable {S : Finset Sweep.Site → ℝ} {x L d K M b α : ℝ} {j : ℕ}
    {f p : ℝ → ℝ}

variable {C p₀ : ℝ}

theorem order (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (u : ℝ) (hu : |u-x| < d) :
    graph f L d (-M) x u < f u ∧ f u < graph f L d M x u := by
  obtain ⟨j,σ,hσ,hj⟩ := exists_piece hd hu
  have ht := scale_pos hd j
  have hl := hd.trans_le hL
  have hh : 0 < (1+K)*(scale d j)^2/L := by positivity
  obtain ⟨h₁,h₂⟩ := between h hK hM hd hL hσ hj
  exact ⟨by linarith only [h₁,hh],by linarith only [h₂,hh]⟩

theorem total (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hp : 2*M*d/L ≤ min p₀ (1/8)) (hc : 0 ≤ C) (hα : 0 < α)
    (ha : Local S K M α p₀ C) :
    fee S (frame f x d K M) (belt f L d K M x) (cut f L d M x 0) ≤
      (2*C)/(1-(1/2:ℝ)^α)*(2*M*d/L)^α := by
  have hm : 0 < M := by linarith only [hM,hK]
  have hl := hd.trans_le hL
  rw [← start]
  refine Rate.tail (by positivity) hα (vanish hs hd ..) ?_
  intro n
  have hv := scale_pos hd n
  have ho (u : ℝ) (hu : |u-x| < d) :=
    ((order h hK hM hd hL u hu).1.trans (order h hK hM hd hL u hu).2).le
  have hu : 2*M*scale d n/L ≤ min p₀ (1/8) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_le hd n) (by positivity)) hl.le).trans hp
  rw [show 2*M*d/L/2^n = 2*M*scale d n/L by
    unfold scale; ring]
  exact (step hs.submod he hd ho K n).trans
    (shell hs.submod he h hK hM hd hL ⟨by positivity,hu⟩ hc ha)

end Read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end

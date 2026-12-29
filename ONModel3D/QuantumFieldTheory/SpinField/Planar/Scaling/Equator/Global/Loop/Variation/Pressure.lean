module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Pivot
public import UniqueCFT.Entropy.Loop.TorqueSelect
public import UniqueCFT.Entropy.Loop.Corner.Depth
public import UniqueCFT.Entropy.Loop.Corner.Force
public import UniqueCFT.Entropy.Loop.Corner.AllForce
import Mathlib.Tactic.NormNum

/-! The projected pressure of an isolated shoulder equals the strip
value for every opening in the half-unit interval. The pivot estimate
is used only for almost every angle. Monotonicity recovers all angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M D : ℝ}

theorem unit_force (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hd : 0 ≤ D) (hh : Step.HalfBound S D)
    (hp : Flux.AllPanels S) : Shoulder.Fillet.UnitForce S (1/2) := by
  obtain ⟨_, _, hb⟩ := hp 6 (by norm_num)
  refine Shoulder.Corner.unitForce hs hf he
    (fun _ hr _ => Shoulder.Corner.one_force hs hf he hd hh hr.le) ?_
  intro s hr
  filter_upwards [pivot hs he hb hr.le, ae_restrict_mem measurableSet_Ioo] with β h hβ
  exact Shoulder.Corner.left_eq_of_graph_eq hr.le hβ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

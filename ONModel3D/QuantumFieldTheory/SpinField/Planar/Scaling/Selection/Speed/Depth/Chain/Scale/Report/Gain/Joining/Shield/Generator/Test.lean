module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Terminal

/-! Repricing and one real forest entry determine a terminal test on
every smaller closed interval of valid widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} (D : Record F W η θ B X)

def tighten {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val) :
    Record F W a θ B X where
  graph := D.graph
  measured := D.measured
  used := D.used
  run := D.run
  one := D.one
  room := hb
  test := D.test
  support := D.support
  cost b h₁ := D.cost b (ha.le.trans h₁)

variable {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val)
    (f : Wide → Table.Map W) (hn : D.Natural) (hf : D.Matches f)

def evolution (f : Wide → Table.Map W) : Reading W := fun b m => D.jet f m b

include hn hf in
theorem generated : (D.tighten ha hb).Scaled (D.evolution f) ∧
    (D.tighten ha hb).Velocity (D.evolution f) := by
  constructor
  · constructor
    intro u v hu huv hv m
    exact (D.scale_iff _ _).mp
      (D.jet_matches f hn hf m u v (ha.trans_le hu) huv hv)
  intro u hu hv m w
  change (∑ i ∈ range (m+1), N.eval W (D.run u i w) (D.jet f (m-i) u)) =
    ((m+1:ℕ):ℝ) * D.jet f (m+1) u w
  rw [jet_succ,mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Nat.succ_pos m)).ne']
  exact sum_congr rfl fun i _ =>
    (D.insertRow_eq hn (D.jet_matches f hn hf (m-i)) u (ha.trans_le hu) hv i w).symm

open UniqueCFT.Report (Law)
open Acceleration.Support (Carrier)
open Pairing (Realized)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} {Q : Ω → I → Law Z}
    {c : ℝ} {g : (I → Z) → ℝ}

include hn hf in
theorem generated_test (hc : 0 < c)
    (hs : ∀ w, ∃ u r : ℝ, u ≤ 2 ∧ Carrier F u r X (D.graph w))
    (he : ∀ w, Realized F a c μ Q g (D.used w) (fun _ : Fin 1 => D.graph w)
      (Slot.price F a.val (D.graph w) * f a w)) :
    (D.tighten ha hb).Test (D.evolution f) c μ Q g := by
  obtain ⟨h₁,h₂⟩ := D.generated ha hb f hn hf
  refine ⟨η.nonneg.trans_lt ha,hc,h₁,h₂,hs,fun w => ?_⟩
  rw [evolution,jet]
  exact he w

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

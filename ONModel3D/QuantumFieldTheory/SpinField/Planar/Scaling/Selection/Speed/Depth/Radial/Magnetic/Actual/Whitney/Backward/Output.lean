module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Output
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair the same bounded posterior output with the two complete rows. Each error is priced by its own reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward

open Filter Finset Reference UniqueCFT.Report MeasureTheory
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Meet.Taylor (table)
open Reverse (Row Test normAt normAt_bound normAt_nonneg Cost mass mass_nonneg)
open Update (Layers posterior average average_apply)
open Update.Clip (order reach gap)
open Actual.Update.Dual (reading Priced)
open Actual.Update.Ring (input Step Physical)
open Meet (PositiveScale)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d n N S s k a j r : ℕ} {K : Channel (width m) A}
    {D δ η y C B : ℝ} {ν : ProbabilityMeasure Ω}
    {p q z p' : Letters A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ L x, 0 < entries p L x} {hq : ∀ L x, 0 < entries q L x}
    {hp' : ∀ L x, 0 < entries p' L x} {hz : ∀ L x, 0 < entries z L x}
    {P H : Layers A} {F G U V : Reverse.Row A S}

omit [Nonempty A] in
theorem supported (hq : ∀ L x, 0 < entries q L x)
    (hF : Update.Dual.Priced q k a 2 F) (hk : 0 < k)
    (h : s ≤ N) (hn : N ≤ S) {X : Test A N} {f : Test A s}
    (he : Moment (table q hq (box N)) k D (X - f ∘ extract h)) :
    |F (Reverse.lift hn X) - F (Reverse.lift (h.trans hn) f)| ≤ 2*(1+(N:ℝ))^a*D := by
  rw [← Reverse.lift_lift h hn,← map_sub,← map_sub]
  exact (hF N hn _).trans (mul_le_mul_of_nonneg_left
    ((Update.Ring.moment_iff hq hk _).mp he) (by positivity))

omit [Nonempty A] in
theorem output {b : ℕ}
    (hF : Update.Dual.Priced p k a 2 F) (hG : Update.Dual.Priced q k a 2 G) (hk : 0 < k)
    (h : s ≤ N) (hn : N ≤ S) {f g : Test A s}
    (hC : 0 < C) (he : Common.Holds hp hq h k C D f g)
    (hv : Near G F b D) :
    |G (Reverse.lift (h.trans hn) g) - F (Reverse.lift (h.trans hn) f)| ≤
      (4*(1+(N:ℝ))^a + C*(1+(N:ℝ))^b)*D := by
  obtain ⟨X,hX,h₁,h₂⟩ := he
  have hh := supported hp hF hk h hn h₁
  have hu := supported hq hG hk h hn h₂
  rw [abs_sub_comm] at hu
  exact (abs_sub_le _ (G (Reverse.lift hn X)) _).trans
    ((add_le_add hu ((abs_sub_le _ (F (Reverse.lift hn X)) _).trans
      (add_le_add (hv.scale hC hn hX) hh))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Backward
end

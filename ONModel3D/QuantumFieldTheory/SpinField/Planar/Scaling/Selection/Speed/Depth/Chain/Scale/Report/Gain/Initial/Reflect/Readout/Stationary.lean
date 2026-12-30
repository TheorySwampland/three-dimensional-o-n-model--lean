module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Rare

/-! The two properties of a stationary letter law used in the mirror comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Reference Carrier
open Recovery.Letter.Restart.Symmetry (Group3)

variable {A : Type} [MeasurableSpace A]

/-- Reflection lower bound for a symmetric local letter test. -/
def Reflected (p : Letters A) (β : Group3 →* Equiv.Perm A) : Prop :=
  ∀ {r l : ℕ} {f : (Site → A) → ℝ}, Reads (box r) f → r < l →
    (∀ a w, f (Spin.carry β a w) = f w) →
    expect p f ≤ Real.sqrt (expect p (paired l f))

/-- A relative upper bound with an additive error for two readings
in the unit interval, separated by a power of the scale. -/
structure Separated (p : Letters A) (d c J : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  gap : 0 < c
  power : 0 < J
  test : ∀ {z : Site} {r t : ℕ} {V : Finset Site} {f g : (Site → A) → ℝ},
    Reads (StatisticalMechanics.move z (box r)) f → Reads V g →
    Disjoint V (StatisticalMechanics.move z (box t)) → (r:ℝ)+1 ≤ d^c*t →
    expect p (f*g) ≤ 2 * expect p f * expect p g + d^J

variable {p : Letters A} {d c J : ℝ} {r t : ℕ} {V : Finset Site}
    {f g : (Site → A) → ℝ}

theorem Separated.center (h : Separated p d c J) (hf : Reads (box r) f)
    (hg : Reads V g) (hd : Disjoint V (box t)) (hr : (r:ℝ)+1 ≤ d^c*t) :
    expect p (f*g) ≤ 2 * expect p f * expect p g + d^J :=
  h.test (z := 0) (r := r) (t := t) (by rwa [Wall.zero_box]) hg (by rwa [Wall.zero_box]) hr

theorem Reflected.signal [Fintype A] [MeasurableSingletonClass A]
    {β : Group3 →* Equiv.Perm A} {p' q' : Letters A} {m l K : ℕ}
    {T : Recovery.Letter.Word A m → ℝ} {θ δ η : ℝ} {b : Bands K}
    {j : Fin (K^2+1)} {e : Bool × Bool}
    (h : Reflected p β) (hp : Tier.Symmetric β p') (hq : Tier.Symmetric β q')
    (hT : ∀ a x, T (Spin.carryWord β a m x) = T x) (hl : b.edge j + m < l) :
    let f := Readout.signal p' q' T θ δ η b j e
    expect p f ≤ Real.sqrt (expect p (paired l f)) :=
  h signal_reads hl (signal_carry hp hq hT)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition

/-! The small set estimate after a prefix at an arrival state. The prefix
starts at the active vertex or in a local window, stops at a time mark in a
window and may carry further clocks of its own. The set is chosen from the
radii left by the prefix and from the active vertex. Its volume is averaged
under the prefix weighted with the continuation to the terminal and divided
by the volume `s^3`; the time on it is measured in units of `s^3 b_s`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter Bridge
open Long.Cone.State Long.Cone.Flow
open Height.Wave (Space)
open scoped ENNReal Topology

/-- The time unit `s^3 b_s` at the scale `s = 2^v`. -/
def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) : ℝ :=
  ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)

/-- A set in the panel, chosen measurably from the radii and the active vertex. -/
structure Choice (S : Arrival) (v : ℕ) where
  set : (↥S.box → ℝ) → ↥S.box → Finset ↥S.box
  inside : ∀ r x, set r x ⊆ S.panel v
  measurable : ∀ x y, MeasurableSet {r | y ∈ set r x}

variable (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)

/-- A window read at the sites of the box, in the coordinates of the panel. -/
def weight (f : Space → ℝ) (y : ↥S.box) : ℝ≥0∞ := ENNReal.ofReal (f (place v S.o y.val))

/-- A time window, in units of `unit`. -/
def timeWeight (w : Space → ℝ) (y : ↥S.box) : ℝ≥0∞ :=
  ENNReal.ofReal (w (place v S.o y.val) / unit ν v)

/-- The panel as a terminal weight. -/
def onPanel (b : ↥S.box) : ℝ≥0∞ := if b ∈ S.panel v then 1 else 0

/-- The clocks of the prefix, measured from the radii of the state. -/
def prefixClocks (l : List (Space → ℝ)) : Reading ↥S.box :=
  fun r => ENNReal.ofReal (clocks S ν v l r)

/-- The mass from a local window to the panel. -/
def localRow (f : Space → ℝ) : ℝ :=
  ∑ a, f (place v S.o a.val) * ∑ b ∈ S.panel v, response S.graph S.q a b

/-- (AD1) Start at the active vertex, end in the panel. -/
def time (w : Space → ℝ) (l : List (Space → ℝ)) (A : Choice S v) : ℝ≥0∞ :=
  marked S.graph (Pi.single S.a 1) (timeWeight S ν v w) (prefixClocks S ν v l) A.set
      (ENNReal.ofReal (unit ν v)⁻¹) (onPanel S v) S.q /
    (Z S.graph S.q * ENNReal.ofReal (S.row v))

/-- The volume for (AD1) and (AD3), relative to `s^3`. -/
def size (w : Space → ℝ) (A : Choice S v) : ℝ≥0∞ :=
  volume S.graph (Pi.single S.a 1) (timeWeight S ν v w) A.set (onPanel S v) S.q /
    (Z S.graph S.q * ENNReal.ofReal (S.row v) * ENNReal.ofReal (((2:ℝ)^v)^3))

/-- (AD3) The continuation ends in the chosen set. -/
def endTime (w : Space → ℝ) (l : List (Space → ℝ)) (A : Choice S v) : ℝ≥0∞ :=
  ended S.graph (Pi.single S.a 1) (timeWeight S ν v w) (prefixClocks S ν v l) A.set S.q /
    (Z S.graph S.q * ENNReal.ofReal (S.row v))

/-- (AD2) Start in the local window `f` of the intact box, end in the panel. -/
def localTime (f w : Space → ℝ) (l : List (Space → ℝ)) (A : Choice S v) : ℝ≥0∞ :=
  marked S.graph (weight S v f) (timeWeight S ν v w) (prefixClocks S ν v l) A.set
      (ENNReal.ofReal (unit ν v)⁻¹) (onPanel S v) S.q /
    (Z S.graph S.q * ENNReal.ofReal (localRow S v f))

/-- The volume for (AD2). -/
def localSize (f w : Space → ℝ) (A : Choice S v) : ℝ≥0∞ :=
  volume S.graph (weight S v f) (timeWeight S ν v w) A.set (onPanel S v) S.q /
    (Z S.graph S.q * ENNReal.ofReal (localRow S v f) * ENNReal.ofReal (((2:ℝ)^v)^3))

/-- (AD4) Start in the local window `f`, end at the active vertex. -/
def reverseTime (f w : Space → ℝ) (l : List (Space → ℝ)) (A : Choice S v) : ℝ≥0∞ :=
  marked S.graph (weight S v f) (timeWeight S ν v w) (prefixClocks S ν v l) A.set
      (ENNReal.ofReal (unit ν v)⁻¹) (Pi.single S.a 1) S.q /
    (Z S.graph S.q * ENNReal.ofReal (S.row v))

/-- The volume for (AD4). -/
def reverseSize (f w : Space → ℝ) (A : Choice S v) : ℝ≥0∞ :=
  volume S.graph (weight S v f) (timeWeight S ν v w) A.set (Pi.single S.a 1) S.q /
    (Z S.graph S.q * ENNReal.ofReal (S.row v) * ENNReal.ofReal (((2:ℝ)^v)^3))

/-- The small set estimate after a prefix in all four versions: along states
ready at the joint scales, a vanishing relative volume of the chosen sets gives
a vanishing relative time on them after the prefix. -/
def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) : Prop :=
  ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
  ∀ 𝒰 : Filter ℕ, 𝒰 ≤ atTop →
  ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) →
  ∀ w f : Space → ℝ, Long.Cone.State.Window w 7 → Long.Cone.State.Window f 7 →
  ∀ l : List (Space → ℝ), (∀ ψ ∈ l, Long.Cone.State.Window ψ 7) →
  ∀ A : (i : ℕ) → Choice (S i) (v i),
    (Tendsto (fun i => size (S i) ν (v i) w (A i)) 𝒰 (𝓝 0) →
      Tendsto (fun i => time (S i) ν (v i) w l (A i)) 𝒰 (𝓝 0) ∧
        Tendsto (fun i => endTime (S i) ν (v i) w l (A i)) 𝒰 (𝓝 0)) ∧
    (Tendsto (fun i => localSize (S i) ν (v i) f w (A i)) 𝒰 (𝓝 0) →
      Tendsto (fun i => localTime (S i) ν (v i) f w l (A i)) 𝒰 (𝓝 0)) ∧
    (Tendsto (fun i => reverseSize (S i) ν (v i) f w (A i)) 𝒰 (𝓝 0) →
      Tendsto (fun i => reverseTime (S i) ν (v i) f w l (A i)) 𝒰 (𝓝 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end

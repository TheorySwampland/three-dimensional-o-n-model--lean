module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region

/-! Single arrival states and their limiting chain moments. A state is a residual table which is intact near its centre, with an active vertex outside. All clocks use the actual absolute times of the bridges started there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Threshold
open Bridge.Prediction (observedSites region)
open Relative.Probe (frame)
open Height.Wave (Space)
open scoped ENNReal Topology InnerProductSpace

/-- The position of `x` relative to `o` in units of the current radius. -/
def place (v : ℕ) (o x : Site) : Space :=
  ((2:ℝ)^v)⁻¹ • (Height.point x - Height.point o)

/-- One potential step, read from the later mark to the earlier one. -/
def step (U w H : Space → ℝ) (x : Space) : ℝ := ∫ y, U (x-y) * w y * H y

/-- The time moment of a chain ending at the origin. -/
def chain (U w H : Space → ℝ) (j : ℕ) : ℝ :=
  (j.factorial:ℝ) * ((step U w)^[j] H) 0

def smear (f : Space → ℝ) (h : Measure Space) (y : Space) : ℝ := ∫ x, f (x-y) ∂h

structure Window (f : Space → ℝ) (r : ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  outside : ∀ x, r < ‖x‖ → f x = 0

/-- The moments of the total time are those of a nonnegative clock, for
all windows of the two ends and of the marks. -/
def Bridged (U : Space → ℝ) : Prop :=
  ∀ (w a b : Space → ℝ) (r : ℝ), Window w r → Window a r → Window b r →
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Iio 0) = 0 ∧
      ∀ j : ℕ, Integrable (fun t => t^j) ρ ∧
        (∫ t, t^j ∂ρ) = (j.factorial:ℝ) * ∫ x, a x * ((step U w)^[j] (step U b 1)) x

def potential (α : ℝ) (g : Point 2 → ℝ) (x : Space) : ℝ := α * g x.ofLp

/-- A condition on a finite box at a scale around a centre. -/
abbrev Demand := ℕ → Site → Finset Site → Prop

/-- At every scale and around every centre all sufficiently large boxes obey the condition. -/
def Demand.Ample (r : Demand) : Prop := ∀ (v : ℕ) (o : Site), ∀ᶠ Λ : Finset Site in atTop, r v o Λ

structure Arrival where
  box : Finset Site
  o : Site
  a : ↥box
  q : ↥box → ℝ

namespace Arrival

variable (S : Arrival)

abbrev graph := freeGraph betaChi_pos.le S.box
abbrev panel (v : ℕ) := observedSites S.box (frame S.o v)
def row (v : ℕ) : ℝ := ∑ b ∈ S.panel v, response S.graph S.q S.a b

/-- The damage of the ordinary and single-marked probes in the panel after
the complete bridge, summed over its terminal vertices. -/
def loss (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (v : ℕ) : ℝ≥0∞ :=
  ∑ b ∈ S.panel v, Marked.total S.graph S.q S.a b (Margin.fine ν ρ S.box S.o v)

structure Ready (M v : ℕ) : Prop where
  intact : Height.Local.Intact S.q S.o (M*2^v)
  outside : S.a.val ∉ region S.o (M*2^v)
  row_pos : 0 < S.row v

/-- The box obeys the condition r at the scale v around the centre. -/
def Wide (r : Demand) (v : ℕ) : Prop := r v S.o S.box

def Small (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (v : ℕ) (ε : ℝ) : Prop :=
  S.loss ν ρ v ≤ ENNReal.ofReal (ε * Margin.bulk ν v * S.row v)

/-- The potential is centred at the actual terminal vertex. -/
def clock (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (w : Space → ℝ)
    (b : ↥S.box) (r : ↥S.box → ℝ) : ℝ :=
  (∑ y, w (place v b.val y.val) * (1 - r y)) /
    (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v))

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (f w : Space → ℝ) (j : ℕ) : ℝ :=
  (∑ b, f (place v S.o b.val) *
    ∫ t, S.clock ν v w b (t 0) ^ j ∂Marked.law S.graph S.q S.a b) / S.row v

end Arrival

/-- Ordered time law of bridges in states with vanishing relative damage
along a fixed sequence of scales. -/
abbrev TimeLaw (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℕ) (ρ : ℝ)
    (r : Demand) (v : ℕ → ℕ) : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
  ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → (∀ i, (S i).Wide r (v i)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), (S i).Small ν ρ (v i) ε) →
    ∃ α : ℝ, 0 < α ∧ Bridged (potential α (Harmonic.Pair.profile ν atTop v .magnetic)) ∧
    ∃ h : Measure Space, h Set.univ ≤ 1 ∧
      ∀ f w : Space → ℝ, Window f 5 → Window w 2 → ∀ j : ℕ,
        Tendsto (fun i => (S i).moment ν (v i) f w j) 𝒰
          (𝓝 (chain (potential α (Harmonic.Pair.profile ν atTop v .magnetic)) w (smear f h) j))

/-- Require the time law along joint limits eventually in a specified family. -/
def LimitOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ)
    (r : Demand) (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v →
    (∀ᶠ i in atTop, P (v i)) → TimeLaw ν M ρ r v

def StateOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ)
    (P : ℕ → Prop) : Prop :=
  ∃ r : Demand, r.Ample ∧ LimitOn ν η M ρ r P

/-- Time law along every joint limit of the harmonic words. -/
def LimitAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ)
    (r : Demand) : Prop :=
  ∀ v : ℕ → ℕ, Harmonic.Limit.Joint ν η atTop v → TimeLaw ν M ρ r v

theorem LimitAt.on {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ρ : ℝ}
    {M : ℕ} {r : Demand} (h : LimitAt ν η M ρ r) (P : ℕ → Prop) :
    LimitOn ν η M ρ r P :=
  fun v hv _ => h v hv

/-- The time law holds once the boxes are large enough at every scale and around every centre. -/
def StateLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (M : ℕ) (ρ : ℝ) : Prop :=
  ∃ r : Demand, r.Ample ∧ LimitAt ν η M ρ r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end

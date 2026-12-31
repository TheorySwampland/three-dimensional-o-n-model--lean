module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Effect
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! The local moment bound on the normalized functional. Both the
original reading and a translated difference use a single denominator,
one set of normalized smooth tests, and one local law per lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open PhaseDiagram Synchronous MeasureTheory Filter
open Determinant (Frame)
open scoped ENNReal

/-- The functional applied to a specified local observable has a smooth
representative of controlled cost. The representative can be obtained by
averaging over internal rotations when the far window is invariant. -/
def Represents (μ : State) (test : Space μ → Prop) (L : List Site) (n : ℕ)
    (X Y : Reading) (A : ℝ) : Prop :=
  ∃ U : Reading, cov μ X Y = cov μ U Y ∧ Admissible μ test L n U A

/-- Data at one common temperature. The grid parameter `n` of the local
averaging can be a small fixed fraction of the magnetic scale. -/
structure Local (β : ℝ) (F : ℕ → Frame) (J : ℕ → ℕ)
    (R : ℕ → Row (Space (XY.freeState β))) (test : ℕ → Space (XY.freeState β) → Prop)
    (L : List Site) (n : ℕ → ℕ) (p : ℝ≥0∞) (ν : ℕ → State)
    (support : ℕ → Reading → Prop) (d C : ℝ) : Prop where
  nonneg : 0 ≤ β
  scale : 0 < d
  cost : 0 < C
  mesh : ∀ᶠ i in atTop, 0 < n i
  signal : ∀ᶠ i in atTop, 0 < (R i).D (J i) ∧ d * (R i).D (J i) ≤ (F i).H
  projection : ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V, test i V →
    ‖(R i).P (J i) V‖ ≤ K * (R i).D (J i)
  near : ∀ᶠ i in atTop, ∀ V : Reading, support i V →
    Represents (XY.freeState β) (test i) L (n i) V (F i).Y
      (eLpNorm V p (ν i).toMeasure).toReal
  far : ∀ᶠ i in atTop, Remote (XY.freeState β) (R i) (J i) L (n i) (F i).Y C

namespace Local

variable {β : ℝ} {F : ℕ → Frame} {J : ℕ → ℕ}
    {R : ℕ → Row (Space (XY.freeState β))} {test : ℕ → Space (XY.freeState β) → Prop}
    {L : List Site} {n : ℕ → ℕ} {p : ℝ≥0∞} {ν : ℕ → State}
    {support : ℕ → Reading → Prop} {d C : ℝ}
    (h : Local β F J R test L n p ν support d C)
include h

theorem bound :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V : Reading, support i V →
      |(F i).ell β V| ≤ K * (eLpNorm V p (ν i).toMeasure).toReal := by
  obtain ⟨B,hB,hp⟩ := h.projection
  have hd := h.scale
  have hc := h.cost
  refine ⟨(2:ℝ)^L.length * B / d * C,by positivity,?_⟩
  filter_upwards [hp,h.mesh,h.signal,h.near,h.far] with i hi hn hs ha hf V hv
  obtain ⟨U,he,hu⟩ := ha V hv
  rw [Frame.ell,he]
  exact hu.bound ENNReal.toReal_nonneg (XY.freeState_stationary h.nonneg) hn hB hs.1 hi hf
    hc.le hd hs.2

/-- The factor `price i z` comes from differentiating the far window once.
For the dyadic experiment this is `‖z‖ / (2^(J i)*N i)`. -/
theorem difference {allow : ℕ → Site → Prop} {price : ℕ → Site → ℝ}
    (ht : ∀ᶠ i in atTop, ∀ z, allow i z → 0 ≤ price i z ∧
      Remote (XY.freeState β) (R i) (J i) L (n i) (moveBy (-z) (F i).Y - (F i).Y)
        (C * price i z))
    (hx : ∀ᶠ i in atTop, ∀ z, allow i z → ∀ V : Reading, support i V →
      Represents (XY.freeState β) (test i) L (n i) V (moveBy (-z) (F i).Y - (F i).Y)
        (eLpNorm V p (ν i).toMeasure).toReal) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ z, allow i z → ∀ V : Reading, support i V →
      |(F i).ell β (moveBy z V) - (F i).ell β V| ≤
        K * price i z * (eLpNorm V p (ν i).toMeasure).toReal := by
  obtain ⟨B,hB,hp⟩ := h.projection
  have hd := h.scale
  have hc := h.cost
  have hμ := XY.freeState_stationary h.nonneg
  refine ⟨(2:ℝ)^L.length * B / d * C,by positivity,?_⟩
  filter_upwards [hp,h.mesh,h.signal,ht,hx] with i hi hn hs ha hf z hz V hv
  obtain ⟨U,he,hu⟩ := hf z hz V hv
  obtain ⟨hr,hy⟩ := ha z hz
  rw [Frame.ell,Frame.ell,← sub_div,move_covariance hμ,he,
    mul_assoc ((2:ℝ)^L.length * B / d) C (price i z)]
  exact hu.bound ENNReal.toReal_nonneg hμ hn hB hs.1 hi hy (mul_nonneg hc.le hr) hd hs.2

end Local

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end

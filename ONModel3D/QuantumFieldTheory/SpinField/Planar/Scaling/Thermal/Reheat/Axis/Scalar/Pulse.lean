module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Pulses
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! Real trace pulses are tested against positive Euclidean depths.
Their analytic continuation in the time gap is fixed by the scalar
two-point function on the positive ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory Set
open Critical.Rotation (EnergyPoint Plane coefficient)
open NonGaussian.Harmonic.Magnetic (length length_pos)
open NonGaussian.Harmonic.Spectrum (Law place place_time)
open Equator.Rigid (Region)
open Equator.Rigid.Special.Axis.Boost (Event)
open Equator.Rigid.Special.Axis.Margin (location)
open Equator.Rigid.Special.Axis.Vacuum (network)
open Equator.Rigid.Special.Axis.Reading (delay delay_diff delay_real)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.GNS.Spectrum.Wick (SameGram)
open scoped InnerProductSpace ContDiff Topology

abbrev Depth := Equator.Rigid.Special.Axis.Embedding.Site

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D : ℝ}

/-- At positive depth, the analytic test of a real pulse uses the
ordinary vacuum two-point function, with the first factor damped. -/
structure TracePulse (G : Ground E) (h : Bounds B F D) where
  point : Depth → E
  gram : SameGram h.atSite point
  wave : Plane → ℂ → ℂ
  analytic : ∀ y, DifferentiableOn ℂ (wave y) {z : ℂ | 0 < z.re}
  euclidean : ∀ t > (0:ℝ), ∀ y, wave y t = coefficient (B.mirrors.axis 0) (h.leg (t/2)) 0 y
  turns : ∀ t > (0:ℝ), ∀ y, wave y t = wave 0 (length (place t y))
  pulse : ∀ U : Region, IsOpen U → ∀ f : Event → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ location 0 ⁻¹' U →
    ∃ x ∈ network G U, x ∈ (Submodule.span ℂ (range point)).topologicalClosure ∧
      ∀ z : Depth, ⟪point z,x⟫_ℂ =
        ∫ p : Event, (f p : ℂ) * wave (p.2-z.2) ((z.1.val:ℂ) + -Complex.I * (p.1:ℂ))

namespace TracePulse

variable {G : Ground E} {h : Bounds B F D} {A : FieldLaw 2 → ℝ}
    {σ : Measure EnergyPoint} (P : TracePulse G h)

private theorem positive {t : ℝ} (ht : 0 < t) (y : Plane) : 0 < length (place t y) := by
  apply length_pos
  intro he
  have he' := congrFun he 0
  rw [place_time,Pi.zero_apply] at he'
  exact ht.ne' he'

include P in
theorem spherical : Spherical h := by
  intro t ht y
  have hp := positive ht y
  rw [← P.euclidean t ht y,P.turns t ht y,P.euclidean _ hp]
  change ⟪h.leg _,B.time 0 (h.leg _)⟫_ℂ = _
  rw [h.leg_pair (half_pos hp) le_rfl,zero_div,add_zero]

theorem pairing (ha : ∀ r > (0:ℝ), ‖h.leg (r/2)‖^2 = (r^6)⁻¹ * A (action (Real.log r) Q))
    (hσ : Law (kernel A Q) σ) (y : Plane) :
    EqOn (P.wave y) (delay σ y) {z : ℂ | 0 < z.re} := by
  have he (t : ℝ) (ht : 0 < t) : P.wave y t = delay σ y t := by
    rw [P.euclidean t ht y,P.spherical t ht y,ha _ (positive ht y),delay_real hσ y ht,kernel]
  have hd : DifferentiableOn ℂ (delay σ y) {z : ℂ | 0 < z.re} :=
    fun _ hz => (delay_diff hσ y hz).differentiableWithinAt
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    exact eventually_mem_nhdsWithin.mono fun t h' => Complex.ofReal_ne_one.mpr (ne_of_gt h')
  exact ((P.analytic y).analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (ht.frequently (eventually_mem_nhdsWithin.mono fun a h' => he _ (one_pos.trans h')).frequently)

end TracePulse
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

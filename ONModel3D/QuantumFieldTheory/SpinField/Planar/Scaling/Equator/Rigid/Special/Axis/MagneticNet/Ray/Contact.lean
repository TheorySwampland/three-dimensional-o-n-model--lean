module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Contact
import Mathlib.Tactic.Linarith

/-! On a quiet net the physical straight contacts of unit radius have
the strip limit as a common linear price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Recovery
open Plane (entropy)
open Lower (StripLimit ArmLimit Scale.units)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p c γ s z : ℝ} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H}

private theorem defect_le {e : ℝ → ℝ} (hq : Window.Pulse.OrderedArm fun v => e v / v)
    (he : ∀ v > (0:ℝ), e v ≤ v*z) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    e u + e v - e (u+v) ≤ min u v * z := by
  have ha {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) : e x ≤ e y := by
    have hh := hq.arm hx hy h
    dsimp only at hh
    rwa [mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne'] at hh
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    linarith only [he u hu,ha hv (add_pos hu hv) (le_add_of_nonneg_left hu.le)]
  · rw [min_eq_right h]
    linarith only [he v hv,ha hu (add_pos hu hv) (le_add_of_nonneg_right hv.le)]

/-- The quiet choice of the moving radius bounds the actual contact on both sides of the disk. -/
theorem contact_bound (h : Calm (entropy ν) α p c γ t) (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hz : StripLimit (entropy ν) t U s z)
    (hc : Lower.Contact.Control (entropy ν) Ω N t U s)
    (hf : FiniteContact (Scale.units N s) Ω 1) :
    ContactBound Ω (planeNet (Scale.units N s)) 1 z := by
  obtain ⟨x,e,hx,he,hb⟩ := arm_rate h hν hU hz
  intro u v hu hv
  have hd := hc x hx e he u v hu hv
  rw [← Lower.Scale.contact N Ω s hu hv,netContact_eq _ _ _ hu hv] at hd
  rw [← ENNReal.ofReal_toReal (hf.finite u v hu hv)]
  exact ENNReal.ofReal_le_ofReal (hd.trans (defect_le (he.ordered hν) hb hu hv))

theorem strip_nonneg (hν : IsFreeBoundaryState betaChi ν) (hz : StripLimit (entropy ν) t U s z) :
    0 ≤ z := by
  obtain ⟨_,_,hb⟩ := Bound.pair hν
  exact ge_of_tendsto (hz (fun _ => s) tendsto_const_nhds) (.of_forall fun i => (hb _).1)

theorem arm_law [TopologicalSpace.SeparableSpace H]
    (h : Calm (entropy ν) α p c γ t) (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hz : StripLimit (entropy ν) t U s z)
    (hc : Lower.Contact.Control (entropy ν) Ω N t U s) (hΩ : ‖Ω‖ = 1)
    (hf : FiniteContact (Scale.units N s) Ω 1)
    (hn : StraightNet Ω (planeNet (Scale.units N s)) 1) :
    ArmLaw (netContact Ω (planeNet (Scale.units N s)) 1) z :=
  hn.armLaw hΩ (strip_nonneg hν hz) (contact_bound h hν hU hz hc hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

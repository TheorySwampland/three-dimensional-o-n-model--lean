module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Straight

/-! One quiet sequence gives the short-arm reading and all
positive compact angular windows. The physical label is chosen
after the time window and the table, with no dependence of the
constant on that choice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


open Probe.Straight
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {r s : ℝ}

theorem Calm.physical (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (s : ℝ) :
    ∀ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      ∀ β ∈ Icc (r*exp (aperture z j)) (s*exp (aperture z j)),
      ∀ a b, -A ≤ a → a ≤ b → b ≤ A →
        |∫ u in a..b, freeSlope (entropy ν) β (t i+u)| ≤ C * exp (-(γ/3)*j) := by
  intro A hA
  obtain ⟨C,hC,hc⟩ := h.uniform_signed hν hr s A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with j hj
  filter_upwards [hj] with i hi β hβ
  have he := exp_pos (aperture z j)
  simpa only [mul_div_cancel₀ _ he.ne'] using
    hi (β/exp (aperture z j)) ⟨(le_div_iff₀ he).mpr hβ.1,(div_le_iff₀ he).mpr hβ.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical angle can lie on either side of the sampled
aperture. The earlier table bounds it and the sampled endpoint
simultaneously. All times in the fixed window use the same shift. -/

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

theorem Calm.compact (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (s : ℝ) :
    ∃ G : ℕ → ℝ → ℝ, Cost t γ G ∧ ∀ᶠ j in atTop, ∀ ρ ∈ Icc r s, ∀ u : ℝ,
      |freeSlope (entropy ν) (exp (aperture z j)*ρ) u - gap (entropy ν) j u| ≤ G j u := by
  obtain ⟨m,hm⟩ := scale_exists s
  have hr' := lt_min hr zero_lt_one
  have hk := (h.positive hν).back m
  have hK := hk.scale (show 0 ≤ ((min r 1 / exp (16*m))^p)⁻¹ by positivity)
  refine ⟨_, (hK.add hK).add (h.positive hν),?_⟩
  filter_upwards [eventually_ge_atTop m] with j hj ρ hρ u
  have hu : ρ ∈ Icc (min r 1) (exp (16*m)) :=
    ⟨(min_le_left ..).trans hρ.1,hρ.2.trans ((le_max_left ..).trans hm)⟩
  have hv : (1:ℝ) ∈ Icc (min r 1) (exp (16*m)) :=
    ⟨min_le_right ..,(le_max_right ..).trans hm⟩
  have ha := h.back_bound hν hj hr' hu u
  have hb := h.back_bound hν hj hr' hv u
  rw [mul_one,abs_sub_comm] at hb
  have hc := (envelope hν h.power.1 (h.aperture_small j) u).2.2.1
  refine (abs_sub_le _ (freeSlope (entropy ν) (exp (aperture z j)) u) _).trans
    (add_le_add ?_ hc)
  exact (abs_sub_le _ (freeSlope (entropy ν) (exp (aperture z (j-m))) u) _).trans
    (add_le_add ha hb)

theorem Calm.uniform_signed (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (s : ℝ) :
    ∀ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ ρ ∈ Icc r s,
      ∀ a b, -A ≤ a → a ≤ b → b ≤ A →
        |∫ u in a..b, freeSlope (entropy ν) (exp (aperture z j)*ρ) (t i+u)| ≤
          C * exp (-(γ/3)*j) := by
  obtain ⟨G,hG,hg⟩ := h.compact hν hr s
  exact uniform (g := fun j ρ => freeSlope (entropy ν) (exp (aperture z j)*ρ))
    h.gamma (h.signed hν) hG (.of_forall fun _ _ _ => slope_integrable hν _)
      hg (.of_forall (gap_integrable hν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Omit
import Mathlib.Tactic.Positivity

/-! Angular mass omitted from the true finite arm. The same bound
applies to every measurable unit mask with the stated tail, with an
explicit division by the measured arm length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

open Solo (signal q mask)

theorem unit (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ t : ℝ,
      smooth α (Tube.arm (entropy ν) 1) t ≤
        C * (1 + smooth α (signal (entropy ν) (q p 1)) t) := by
  obtain ⟨Q,h⟩ := rule hν ha ha'
  have := coefficient_nonneg Q
  exact ⟨2+8*coefficient Q,by positivity,fun _ hp t => (absorbed hν ha h hp t).unit⟩

theorem expense (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ ε ∈ Ioc (0:ℝ) 1, ∀ m : ℝ → ℝ,
      Inner.AngleTest m → (∀ θ > 0, 1-m θ ≤ ε/θ) → ∀ v ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
      Weighted α (omitted (entropy ν) m v) t ∧
      smooth α (omitted (entropy ν) m v) t ≤
        C*(ε^(3/200:ℝ)/v)*(1+smooth α (signal (entropy ν) (q p 1)) t) := by
  obtain ⟨Q,h⟩ := rule hν ha ha'
  refine ⟨price Q,(price_pos Q).le,fun p hp ε he m hm hc v hv t => ?_⟩
  have hs := Plane.strip hν
  have hd := h.positive he
  have hh := (Compare.hard hs ha hv.1 hd (Prefix.straight hν ha t)).1
  have hi := (Prefix.secant hν ha hv.1 t).scale (ε/cutoff Q ε)
  have hu : Estimate α t (fun x => Probe.Straight.loss (entropy ν) (cutoff Q ε) v x +
      ε/cutoff Q ε * arm (entropy ν) v x)
      (price Q * (ε^(3/200:ℝ)/v) * (1+charge (entropy ν) α p t)) := by
    refine ⟨hh.add hi,?_⟩
    rw [Solo.smooth_sum hh hi,Solo.smooth_scale]
    exact payment hν ha h hp he hv t
  exact hu.mono ha (omitted_measurable hs hm hv.1) (omitted_nonneg hs hm hv.1)
    (omitted_le hs (Plane.reflection hν) hm he.1 hc hv.1 hd)

/-- The omitted reading on the unit arm for the actual averaged aperture. -/
theorem omitted_unit (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ ε ∈ Ioc (0:ℝ) 1, ∀ C₀ ≥ (0:ℝ),
      C₀ * (p + ε^(1/12:ℝ)) ≤ 1/2 → ∀ t : ℝ,
      Weighted α (omitted (entropy ν) (mask C₀ p ε) 1) t ∧
      smooth α (omitted (entropy ν) (mask C₀ p ε) 1) t ≤
        C*ε^(3/200:ℝ)*(1+smooth α (signal (entropy ν) (q p 1)) t) := by
  obtain ⟨C,hC,h⟩ := expense hν ha ha'
  refine ⟨C,hC,fun p hp ε he C₀ hc hm t => ?_⟩
  have ht : Inner.AngleTest (mask C₀ p ε) := by
    refine ⟨Compare.mask_measurable ..,fun θ hθ => ?_⟩
    rcases hθ.eq_or_lt with rfl|hθ
    · simp [mask,Solo.cap,q,Real.zero_rpow hp.1.ne']
    obtain ⟨hl,hu,_⟩ := Solo.Mask.bounds hc hp.1 he hm hθ
    exact ⟨(div_nonneg (le_min (rpow_nonneg (by positivity) _) zero_le_one) zero_le_two).trans hl,hu⟩
  simpa only [div_one] using h _ hp _ he _ ht
    (fun _ hθ => (Solo.Mask.bounds hc hp.1 he hm hθ).2.2) 1 ⟨zero_lt_one,le_rfl⟩ t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

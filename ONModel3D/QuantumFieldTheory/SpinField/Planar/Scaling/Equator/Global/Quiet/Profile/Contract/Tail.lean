module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Linear
import Mathlib.Tactic.Linarith

/-! The difference of the original and narrowed sensors is a
positive test. Source monotonicity on this test transfers the
same outer truncation bound to every narrower sensor. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical NonGaussian MeasureTheory Filter Set Real Sphere
open Sphere.Probe (mean)
open Sphere.Barrier.Taylor (mean_linear)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {s e : ℝ}

theorem tail_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : 0 < s) (he : 0 < e) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {L : ℝ} (hL : side s ≤ L) (t : ℝ) {r R : ℝ}
      (hr : 0 < r) (hR : 0 < R), r₀ ≤ r → r ≤ R →
      mean (actual ν S t) (front hν t hs.le hR) (cap hν t hs hL) -
        mean (actual ν S t) (front hν t hs.le hr) (cap hν t hs hL) ∈ Icc 0 e := by
  obtain ⟨r₀,hr₀,h⟩ := Profile.tail_small hν hS hs he
  refine ⟨r₀,hr₀,?_⟩
  intro L hL t r R hr hR ha hb
  have hm := front_mono hν hs.le hr t hR hb
  have hf := front_window hν hs.le hr t
  have hg := front_window hν hs.le hR t
  have hu := cap_window hν hs hL t
  have hv := sub_window hu (Profile.cap_window hν hs.le t) (cap_shrink hν hs hL t)
  have hle := source_mono hν hS t hf hg hv hm
  rw [(mean_linear (actual_regular hν hS t) hf).map_sub,
    (mean_linear (actual_regular hν hS t) hg).map_sub] at hle
  refine ⟨sub_nonneg.mpr (source_mono hν hS t hf hg hu hm),?_⟩
  linarith only [hle,(h t hr hR ha hb).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Master
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform exterior bound for the actual planar entropy. The box
threshold is chosen separately for each disk and lattice placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)

theorem round {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C d : ℝ, DiskExterior (entropy ν) C d := by
  obtain ⟨K,hK,hA⟩ := Prior.amplitude_bound
  obtain ⟨C,hC,hB⟩ := Prior.Sheet.bound 2 1
  let G := 5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C)))
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨8*G,800,fun r w hr hw hw' => ?_⟩
  apply Round.exterior_le hν r w _ hw
  intro ω
  let F : Round.Frame := ⟨ω,r,hr.le⟩
  let e := w/4
  have he : 192 < e := by unfold e; linarith only [hw']
  have h2 : 0 ≤ 2*e := by unfold e; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (F.extent (18 * (F.size + e))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow le_rfl).extent (18 * ((F.grow le_rfl).size + e))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow h2).extent (18 * ((F.grow h2).size + e)))] with n hn hn₀ hn₂
  intro P Q hp hq hP hQ
  have hs := F.separated he hC (fun s o hs ho J A B => hB n s o hs ho J A B)
    hK (fun Z A B T => hA n Z A B T) h2 hn hn₀ hn₂ (Finset.empty_subset _)
    (by simpa using hp) (by simpa using hq) (fun i hi => sub_nonpos.mpr (hP i hi))
    (fun i hi => by
      change 4*(w/4) ≤ ‖position ω i‖ - r
      linarith only [hQ i hi])
  have hsize : F.size / e = 8 * (r/w) := by
    change 2*r / (w/4) = _
    field_simp
    norm_num
  rw [hsize] at hs
  refine hs.trans ?_
  change G * (1 + 8 * (r/w)) ≤ _
  linarith only [hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Bound
end

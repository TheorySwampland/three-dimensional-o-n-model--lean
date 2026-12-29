module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Dyadic.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fixed

/-! The dyadic difference is the integral of the same two physical
entries over the actual latitude weight. Each positive mesh has an
integrable reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Loop (Weight patch)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {η : ℝ × ℝ → ℝ} {m : ℕ}

theorem Observation.field_integrable (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hm : 0 < m) :
    Integrable (field (poleValue Ω (planeNet P)) (increment Ω (planeNet P)) m)
      (Loop.Probe.distribution hw hn).toMeasure := by
  obtain ⟨n,hp⟩ := Loop.Probe.positive_mass
  exact integrable_reading (q.pole_test hw hn hs zero_le_one hp).1
    (fun _ hk ht => (q.increment_test hw hn hs zero_le_one hp hm hk ht).1)

theorem Observation.vacuum_integrable (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hm : 0 < m) :
    Integrable (vacuum (poleValue Ω (planeNet P)) (increment Ω (planeNet P)) η m) :=
  joint_integrable (q.field_integrable hw hn hs hm)

theorem Observation.dyadic_integral (q : Observation ν Ω P t)
    (hw : Weight η) (hn : 0 ≤ η) (hs : tsupport η ⊆ patch) (hm : 0 < m) :
    let J := poleValue Ω (planeNet P)
    let K := increment Ω (planeNet P)
    let D := (∫ z, vacuum J K η m z) - (∫ z, vacuum J K η (2*m) z)
    D = 16*m*(2*(∫ z, η z * K (2*m) 1 (Loop.Ratio.radius z)) +
      (∫ z, η z * K (2*m) 2 (Loop.Ratio.radius z))) ∧ 0 ≤ D := by
  have hm' : 0 < 2*m := by omega
  have hf := q.field_integrable hw hn hs hm
  have hg := q.field_integrable hw hn hs hm'
  obtain ⟨n,hp⟩ := Loop.Probe.positive_mass
  have h₁ := (q.increment_test hw hn hs zero_le_one hp hm' (by decide : 0 < 1) (by omega)).1
  have h₂ := (q.increment_test hw hn hs zero_le_one hp hm' (by decide : 0 < 2) (by omega)).1
  have he := q.dyadic hw hn hs
  simp only [vacuum]
  rw [← Loop.Probe.transfer hw hn hf, ← Loop.Probe.transfer hw hn hg,
    ← Loop.Probe.transfer hw hn h₁, ← Loop.Probe.transfer hw hn h₂, ← integral_sub hf hg]
  constructor
  · rw [integral_congr_ae (he.mono fun _ h => (h m hm).1), integral_const_mul,
      integral_add (h₁.const_mul 2) h₂, integral_const_mul]
  · exact integral_nonneg_of_ae (he.mono fun _ h => (h m hm).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end

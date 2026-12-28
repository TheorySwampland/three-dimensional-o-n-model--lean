module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Scale

/-! Use the infinite-volume magnetization to select one weak-field
threshold for the count estimate on all sufficiently large cubes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open Filter MeasureTheory StatisticalMechanics NonGaussian Threshold
open PhaseDiagram.Threshold (Side)
open Current.Field (work magnet magnet_pos rotor)
open Row (ball volume factor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem uniform_entry (hν : IsFreeBoundaryState betaChi ν) (hs : Row.SingleRoot ν) :
    ∃ L : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ, 1 ≤ t → ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν t) → work t h ≤ 1 →
      ∀ᶠ P : Side in atTop, Entry (rotor P hh.le) (ball t) (ball ((L+1)*t))
        (1 + (work t h)⁻¹) (error L) := by
  obtain ⟨L,K,hK,hentry⟩ := hs
  obtain ⟨a,ha,hw⟩ := weak L hK
  refine ⟨L,a,ha,fun t ht h hh hm hg => ?_⟩
  have hp := magnet_pos hh
  obtain ⟨hm',hu⟩ := hw _ _ (boxDensity_pos hν ht) hp hm
  obtain ⟨h₁,h₂⟩ := entry_parameters hν hK ht hh hu
  have hx := hentry t ht h hh (2 * magnet h) (by positivity) hm'
  filter_upwards [hx,(Row.magnet_limit hh).eventually
    (gt_mem_nhds (show magnet h < 2 * magnet h by linarith))] with P hP hv
  refine local_entry hh ht (by positivity) hv.le ?_ hK.le (boxSum_pos hν t) h₁ h₂ (hP hv.le)
  unfold work at hg
  linarith only [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Preparation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A fixed depth of the block construction preserves the actual
joint visit filter. Its conformal exponent automatically satisfies
the strict bound needed for noise control. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Layer.Band.Tree (combine)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}

theorem dimension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hc : ConformalLaw μ Δ) :
    1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨η,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,_⟩ := hg.calibrated hν hS hp hμ (scales hc)
  exact ⟨by linarith only [hl,hg.gap],by linarith only [hu,hg.gap]⟩

theorem revisit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (m k : ℕ) :
    Tendsto (combine m)^[k] (joint hν S p μ c) (joint hν S p μ c) := by
  have ht : Tendsto id (joint hν S p μ c) atTop :=
    tendsto_id.mono_left (inf_le_left.trans inf_le_left)
  obtain ⟨hb,hr⟩ := Recovery.Letter.Unit.continued hν hS hp hμ (scales hΔ) ht
    (along.mono_left inf_le_left) m k
  have he := tendsto_comap_iff.mp (tendsto_inf.mp hr).2
  have hv := visits hν hS hp hμ hΔ hc m k
  exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨hb,tendsto_comap_iff.mpr he⟩,
    tendsto_comap_iff.mpr hv.1.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

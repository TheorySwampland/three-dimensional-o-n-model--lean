module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Conditional
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Partition

/-! Joint measurability of the corrected replica test in all tables and
readings. No derivatives of the observation normalizer enter this test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Replica Coordinate
open Linear (replica)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E]
  {b σ : ℝ} {d : ι → ℝ} {T : Stack κ ι → Stack κ ι}

theorem measurable_reference {Ω : Type*} [MeasurableSpace Ω]
    (u v : E → ι) (J : E → ℝ) (hb : 0 < b) (d : ι → ℝ) (τ : κ → ℝ)
    {A : Ω → κ → ι → ℝ} (hA : ∀ a, Measurable (fun ω => A ω a))
    {z : Ω → κ × ι → ℝ} (hz : Measurable z) :
    Measurable (fun ω => Tangent.H u v J b d τ (A ω) (z ω)) := by
  have hF : Measurable (Angular.F u v J 0) := (Angular.continuous_Z u v J 0).measurable.log
  refine Finset.measurable_sum _ fun a _ => ?_
  have ha : Measurable fun ω => replica (z ω) a :=
    Measurable.of_eval fun i => (measurable_pi_apply (a, i)).comp hz
  have hw := measurable_decode_comp hb (measurable_const (a := d)) ha
  refine ((hF.comp hw).add (hF.comp (measurable_const.sub hw))).add
    (Finset.measurable_sum _ fun i _ => ?_)
  have hi := (measurable_pi_apply (a, i)).comp hz
  have h1 := (measurable_speed hb (measurable_const (a := d i)) hi).log
  have h2 := measurable_radius hb (measurable_const (a := d i)) hi
  exact h1.sub (((h2.sub ((measurable_pi_apply i).comp (hA a))).pow_const 2).div_const _)

theorem Motion.measurable_test (hT : Motion T) (u v : E → ι) (J : E → ℝ)
    (hb : 0 < b) (d : ι → ℝ) (γ : κ → Bool) (σ : ℝ)
    {U : (ι → ℝ) → ℝ} (hU : Measurable U) : Measurable (test u v J b d γ σ T U) := by
  let z (ω : Sample κ ι) := encode b (fun p => d p.2) ω.1
  have hz : Measurable z := (measurable_encode _ _).comp measurable_fst
  have hw := hT.measurable.comp hz
  have hA (a : Option κ) : Measurable fun ω : Sample κ ι => reading γ ω.2 a :=
    (continuous_reading γ a).measurable.comp measurable_snd
  have h1 := measurable_reference u v J hb d (Replica.scale γ σ) hA hw
  have h2 := measurable_reference u v J hb d (Replica.scale γ σ) hA hz
  have h3 := hU.comp ((measurable_replica none).comp
    (measurable_decode_comp hb (measurable_const (a := fun p : Option κ × ι => d p.2)) hw))
  exact (h3.add (h1.sub h2)).add ((measurable_log_det T).comp hz)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end

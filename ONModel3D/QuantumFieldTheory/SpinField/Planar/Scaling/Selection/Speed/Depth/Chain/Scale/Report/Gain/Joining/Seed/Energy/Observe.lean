module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Chart

/-! Control sums of readings in the same norm before and after
passing to the spin and report marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Finset
open Recovery.Layer.Band.Tree (combine child)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
variable {A Y : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace Y] {m R L k ℓ : ℕ} {v : Site} {e : Experiment (Word A m) Y}
    (b : Tilt.Field e v R R L) {X : ℝ}

def factor (ω : Y) := b.W 0 (Carrier.extend (Seed.read e.report v R ω) 0)

def sample (F : Word A (combine R m) × Ω → ℝ) : Y → ℝ :=
  F ∘ Tilt.jointRead e b.spin v R

def terms (ℓ : ℕ) (a : ↥(box m)) := sample b (term b.ν b.P a.val ℓ)

theorem observe (hr : b.Realizes 0 ℓ) :
    e.energy v (3*ℓ) =ᵐ[e.μ.toMeasure] factor b + ∑ a, terms b ℓ a := by
  have hz : (0:Site) ∈ box 0 := (box_mem_iff _ _).mpr fun i => by simp
  filter_upwards [hr 0 hz] with ω h
  rw [Pi.add_apply,Finset.sum_apply]
  simp only [add_zero,child,smul_zero,zero_add] at h
  exact h.symm

theorem aggregate (hk : 1 ≤ k)
    (F : ↥(box m) → Word A (combine R m) × Ω → ℝ)
    (hm : ∀ a, MemLp (F a) k b.joint.toMeasure)
    (hf : ∀ a, lpNorm (F a) k b.joint.toMeasure ≤ X) :
    lpNorm (∑ a, sample b (F a)) k e.μ.toMeasure ≤ (box m).card * X := by
  have hp : MeasurePreserving (Tilt.jointRead e b.spin v R) e.μ.toMeasure b.joint.toMeasure :=
    ⟨Tilt.joint_measurable e b.measurable v R,rfl⟩
  have hs (a) : MemLp (sample b (F a)) k e.μ.toMeasure :=
    (hm a).comp_measurePreserving hp
  refine (lpNorm_sum_le (fun a _ => hs a) (by exact_mod_cast hk)).trans ?_
  have he (a) : lpNorm (sample b (F a)) k e.μ.toMeasure ≤ X := by
    unfold sample
    rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving (hm a).aestronglyMeasurable hp,
      toReal_eLpNorm]
    exact hf a
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun a _ => he a)

theorem sub_sample (F G : Word A (combine R m) × Ω → ℝ) :
    sample b F - sample b G = sample b (F - G) := rfl

set_option maxHeartbeats 650000 in
theorem measured_step (hk : 1 ≤ k)
    (hr : b.Realizes 0 ℓ) (hs : b.Realizes 0 (ℓ+1))
    (hf : ∀ a ∈ box m, lpNorm (term b.ν b.P a (ℓ+1) - term b.ν b.P a ℓ) k b.joint.toMeasure ≤ X) :
    lpNorm (e.energy v (3*(ℓ+1)) - e.energy v (3*ℓ)) k e.μ.toMeasure ≤ (box m).card * X := by
  have h := (observe b hs).sub (observe b hr)
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib] at h
  rw [← toReal_eLpNorm,eLpNorm_congr_ae h,toReal_eLpNorm]
  simp only [terms,sub_sample]
  exact aggregate b hk (fun a => term b.ν b.P a.val (ℓ+1) - term b.ν b.P a.val ℓ)
    (fun a => (term_mem (μ := b.joint.toMeasure) b.reported a.val (ℓ+1) k).sub (term_mem (μ := b.joint.toMeasure) b.reported a.val ℓ k))
    (fun a => hf a.val a.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end

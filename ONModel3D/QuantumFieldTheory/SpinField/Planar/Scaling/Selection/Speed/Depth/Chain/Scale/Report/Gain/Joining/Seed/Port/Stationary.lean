module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Project

/-! On the reduced tape, the complete posterior is determined by
its invariance and its preserved pins. This identifies all local
gradients on a common set of full measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

variable {A W : Type} [Fintype A] [Fintype W] [MeasurableSpace A] [MeasurableSpace W]
    [MeasurableSingletonClass A] [MeasurableSingletonClass W]
    {Λ Γ T : Finset Site} {R L : ℕ} {w : Weight Λ W}
    {P : Sensor A 0 L} {D H : Evidence W} {E : Evidence (Word A R)}

variable {p : Project Λ W A R Γ} {μ : Measure (Word A R × Ω)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure w.law]

namespace Project

omit [IsProbabilityMeasure w.law] in
theorem Match.stay (h : p.Match D E) (x : Tape A R Γ) :
    ∀ᵐ y ∂p.reduced w D x, E.same x y := by
  have hm : MeasurableSet {y : Tape A R Γ | E.same x y} := by
    have hr (y : Tape A R Γ) : E.same x y ↔
        (∀ i : ↥Γ, i.val ∈ E.pins → x.1 i = y.1 i) ∧ E.code x.2 y.2 :=
      ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
    simp only [hr,Set.ofPred_and,Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_)
      (measurable_snd (Set.toFinite {z : Word A R | E.code x.2 z}).measurableSet)
    exact measurableSet_eq_fun measurable_const ((measurable_pi_apply i).comp measurable_fst)
  rw [reduced,Kernel.comap_apply,Kernel.map_apply _ p.measurable,
    ae_map_iff p.measurable.aemeasurable hm]
  filter_upwards [w.stay D (p.lift x)] with y hy
  simpa only [p.right] using (h _ _).mp hy

theorem identify [MeasurableSpace.CountableOrCountablyGenerated (Tape A R Γ) (Tape A R Γ)]
    (hc : Covers L Γ T) (ht : T ⊆ box R) (hs : Stationary P μ)
    (hw : μ.map (record Γ) = w.law.map p.view) (h : p.Match D (evidence A R L Γ T)) :
    ∀ᵐ q ∂μ, row P Γ T q = p.reduced w D (record Γ q) := by
  have hi := invariant hc ht hs
  have hr := h.stationary (w := w)
  rw [← hw] at hr
  have he : update P R Γ T =ᵐ[μ.map (record Γ)] p.reduced w D := by
    refine unique hi hr ?_ ?_
    · exact fun x => (Posterior.fixed x).mono fun _ hy =>
        ⟨(update_same hc hy).symm,(h.same hy).symm⟩
    exact fun x => (h.stay x).mono fun _ hy =>
      ⟨(update_same hc hy).symm,(h.same hy).symm⟩
  filter_upwards [ae_of_ae_map (record_measurable Γ).aemeasurable he] with q hq
  exact (update_eq hc q).symm.trans hq

end Project

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end

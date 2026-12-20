module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.TwoStep
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Surface

/-! Two-step invariance of the tail projection in continuity/marginal.md,
lines 38–42, using the two reflected pairings of continuity/tail.md,
lines 65–80. The first direction uses no critical-temperature assumption. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory QuantumFieldTheory.SpinField.Critical.Tail

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem two_step_first (hβ : 0 < β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (F : C(SpinConfiguration N,ℝ)) :
    Joining.P μ F ∘ shift (Layer.step + Layer.step) =ᵐ[μ.toMeasure] Joining.P μ F := by
  have hr (v : Site) : (Joining.law μ v).map Layer.reflectPair = Joining.law μ v :=
    Removal.reflected_law hβ (Joining.law_gibbs ht hg v)
      (Layer.exchange hβ (Joining.law_stationary ht v) (Joining.law_gibbs ht hg v).surface)
  exact Joining.two_step ht (hr 0) (hr Layer.step) F

theorem two_step_sum {Y : SpinConfiguration N → ℝ} (ht : IsTranslationInvariant μ)
    (hstep : ∀ j : Fin 3, Y ∘ shift ((Pi.single j 1 : Site) + Pi.single j 1) =ᵐ[μ.toMeasure] Y)
    (x : Site) : Y ∘ shift (x+x) =ᵐ[μ.toMeasure] Y := by
  have hz : Y ∘ shift 0 =ᵐ[μ.toMeasure] Y := by
    rw [show shift (N := N) 0 = id by funext σ i; simp [shift], Function.comp_id]
  have hmove (a b : Site) (hb : Y ∘ shift b =ᵐ[μ.toMeasure] Y) :
      Y ∘ shift (a+b) =ᵐ[μ.toMeasure] Y ∘ shift a := by
    have ha : MeasurePreserving (shift a) μ.toMeasure μ.toMeasure := ht a
    filter_upwards [ha.quasiMeasurePreserving.tendsto_ae.eventually hb] with σ hσ
    have he : shift b (shift a σ) = shift (a+b) σ := by
      funext i
      simp only [shift, add_assoc]
    change Y (shift (a+b) σ) = Y (shift a σ)
    rw [← he]
    exact hσ
  let H : AddSubgroup Site :=
    { carrier := {a | Y ∘ shift a =ᵐ[μ.toMeasure] Y}
      zero_mem' := hz
      add_mem' := fun {a b} ha hb => (hmove a b hb).trans ha
      neg_mem' := fun {a} ha => by
        have h := hmove (-a) a ha
        rw [neg_add_cancel] at h
        exact h.symm.trans hz }
  change x + x ∈ H
  rw [← Finset.univ_sum_single x, ← Finset.sum_add_distrib]
  refine H.sum_mem fun j _ => ?_
  have h := H.zsmul_mem (show (Pi.single j 1 : Site) + Pi.single j 1 ∈ H from hstep j) (x j)
  simpa only [smul_add, ← Pi.single_smul, zsmul_eq_mul, mul_one, Int.cast_id] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end

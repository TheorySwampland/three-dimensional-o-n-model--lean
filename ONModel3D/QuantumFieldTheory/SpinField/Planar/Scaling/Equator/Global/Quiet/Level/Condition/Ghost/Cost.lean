module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Equality

/-! The information of two white tables under the law of an interaction
graph, given pinned spins and a third table, is the averaged posterior
information of the graph. All four likelihoods use the same graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge (Channel Layout UsesPins labels_join excess)
open Equator.Window.Bridge.Channel (Data)
open Equator.Window.Ramp.White (Tag Sample On labels)

variable {K L R E : Type} [Fintype K] [Fintype L] [Fintype R] [Fintype E]
    {Λ S : Finset Site} {X : ℝ} {D U V : Finset Tag}
    {A : Channel ↥Λ K} {B : Channel ↥Λ L} {C : Channel ↥Λ R}

local notation "T" => observedSites Λ S
local notation "Q" => Equator.Window.Ramp.White.law

section Density

variable (l : Layout A X D) (g : NonGaussian.Bridge.Graph ↥Λ E) (σ₀ : SpinConfiguration 2)

theorem formula (hs : S ⊆ Λ) {F : Sample → ℝ} (hm : Measurable F) (hf : On S D F) :
    (∫ p, F p ∂Q (graphLaw g σ₀) X) =
      ∫ p, F p * Real.exp (A.logRatio g T (l.project p)) ∂Equator.Window.Ramp.White.base := by
  let f := F ∘ l.write
  have he (p) : f (l.project p) = F p := l.write_project hs hf p
  have hfm : Measurable f := hm.comp l.write_meas
  have hu : UsesPins T f := l.pull_pins hs hf
  have ha := integral_project l g σ₀ hfm hu
  simp_rw [he] at ha
  rw [ha, A.reference, integral_withDensity_eq_integral_toReal_smul
    (A.ratio_meas g T).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hh := integral_map (μ := Equator.Window.Ramp.White.base) l.project_meas.aemeasurable
    ((A.ratio_meas g T).mul hfm).aestronglyMeasurable
  rw [l.base_preserving.map_eq] at hh
  simp only [ENNReal.toReal_ofReal (A.ratio_pos ..).le,smul_eq_mul]
  refine hh.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  dsimp only [Pi.mul_apply]
  rw [he,Channel.logRatio,Real.exp_log (A.ratio_pos ..),mul_comm]

theorem graph_density (hs : S ⊆ Λ) :
    Equator.Window.Ramp.Dual.Density Equator.Window.Ramp.White.same Equator.Window.Ramp.White.base
      (Q (graphLaw g σ₀) X) (labels S D) (A.logRatio g T ∘ l.project) where
  meas := (A.logRatio_meas g T).comp l.project_meas
  use := Equator.Window.Ramp.White.on_iff.mp (l.push_pins (A.logRatio_pins g T))
  finite := l.log_integrable g T _
  formula _ hm hf := formula l g σ₀ hs hm (Equator.Window.Ramp.White.on_iff.mpr hf)

def entry (p : Sample) := A.logRatio g T (l.project p)

theorem entry_integrable (S : Finset Site) :
    Integrable (entry (S := S) l g) (Q (graphLaw g σ₀) X) := l.log_integrable _ _ _

theorem fee_eq (hs : S ⊆ Λ) :
    Equator.Window.Ramp.Dual.cost Equator.Window.Ramp.White.same Equator.Window.Ramp.White.base
      (Q (graphLaw g σ₀) X) (labels S D) = ∫ p, entry (S := S) l g p ∂Q (graphLaw g σ₀) X :=
  (graph_density l g σ₀ hs).compute

end Density

variable (a : Layout A X D) (b : Layout B X U) (c : Layout C X V)
    (g : NonGaussian.Bridge.Graph ↥Λ E) (σ₀ : SpinConfiguration 2)

include a b c in
theorem excess_eq (hs : S ⊆ Λ) (hu : Disjoint D U) (hv : Disjoint D V) (hw : Disjoint U V) :
    excess (graphLaw g σ₀) X (U.image Sum.inr) (labels S D) (V.image Sum.inr) =
      A.info B C g T := by
  let l := a.join b hu
  let r := a.join c hv
  let j := a.join (b.join c hw) (disjoint_union_right.mpr ⟨hu,hv⟩)
  let P := Q (graphLaw g σ₀) X
  let W := A.join (B.join C)
  let F := A.difference B C g T
  have hm : Measurable F := A.difference_meas B C g T
  have hf : UsesPins T F := A.difference_pins B C g T
  have hd (p : Sample) : F (j.project p) =
      entry (S := S) j g p + entry (S := S) a g p - entry (S := S) l g p - entry (S := S) r g p := by
    simp only [F,Channel.difference,entry,j,l,r,Layout.project_join]
    rfl
  have hi₁ := entry_integrable j g σ₀ S
  have hi₂ := entry_integrable a g σ₀ S
  have hi₃ := entry_integrable l g σ₀ S
  have hi₄ := entry_integrable r g σ₀ S
  have hi : Integrable (F ∘ j.project) P :=
    (((hi₁.add hi₂).sub hi₃).sub hi₄).congr (ae_of_all _ fun p => (hd p).symm)
  have hj : Integrable F (W.joint g T).toMeasure := by
    have ht : Integrable id (P.map (F ∘ j.project)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        (hm.comp j.project_meas).aemeasurable).mpr hi
    have he : P.map (F ∘ j.project) = (W.joint g T).toMeasure.map F := projected_law j g σ₀ hm hf
    rw [he] at ht
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp ht
  have hc : excess (graphLaw g σ₀) X (U.image Sum.inr) (labels S D) (V.image Sum.inr) =
      (∫ p, entry (S := S) j g p ∂P) + (∫ p, entry (S := S) a g p ∂P) -
        (∫ p, entry (S := S) l g p ∂P) - ∫ p, entry (S := S) r g p ∂P := by
    rw [← fee_eq j g σ₀ hs,← fee_eq a g σ₀ hs,← fee_eq l g σ₀ hs,← fee_eq r g σ₀ hs]
    simp only [excess,labels_join,image_union,union_comm (U.image Sum.inr) (labels S D),union_assoc]
  rw [hc,← A.compute_info B C g T hj,← integral_project j g σ₀ hm hf]
  simp_rw [hd]
  have h₅ : Integrable (fun p => entry (S := S) j g p + entry (S := S) a g p) P := hi₁.add hi₂
  have h₆ : Integrable (fun p => entry (S := S) j g p + entry (S := S) a g p -
      entry (S := S) l g p) P := h₅.sub hi₃
  rw [integral_sub h₆ hi₄,integral_sub h₅ hi₃,integral_add hi₁ hi₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end

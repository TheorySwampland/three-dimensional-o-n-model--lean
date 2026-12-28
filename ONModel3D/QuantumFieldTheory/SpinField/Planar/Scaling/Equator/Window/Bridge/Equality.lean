module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Increment

/-! Match the finite white entropy excess to the averaged posterior
information. The four likelihoods are computed in the very same
free graph, including their common record of pinned spins. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Ramp.White (Tag Sample On labels)
open Ramp (Label)
variable {K L R : Type} [Fintype K] [Fintype L] [Fintype R]
    {Λ S : Finset Site} {β X : ℝ} {D U V : Finset Tag}
    {A : Channel ↥Λ K} {B : Channel ↥Λ L} {C : Channel ↥Λ R}

theorem labels_join (S : Finset Site) (D U : Finset Tag) :
    labels S (D ∪ U) = labels S D ∪ U.image Sum.inr := by
  simp only [labels,image_union,union_assoc]

namespace Layout
variable (a : Layout A X D) (b : Layout B X U) (c : Layout C X V)
    (σ₀ : SpinConfiguration 2) (hβ : 0 ≤ β)

local notation "T" => observedSites Λ S
local notation "G" => freeGraph hβ Λ

def entry (a : Layout A X D) (hβ : 0 ≤ β) (S : Finset Site) (p : Sample) :=
  A.logRatio (freeGraph hβ Λ) (observedSites Λ S) (a.project p)

def fee (a : Layout A X D) (σ₀ : SpinConfiguration 2) (hβ : 0 ≤ β) (S : Finset Site) :=
  ∫ p, a.entry hβ S p ∂Ramp.White.law (volumeLaw β Λ 0 σ₀) X

theorem fee_eq (hs : S ⊆ Λ) :
    a.fee σ₀ hβ S = Ramp.Dual.cost Ramp.White.same Ramp.White.base
      (Ramp.White.law (volumeLaw β Λ 0 σ₀) X) (labels S D) :=
  (a.cost σ₀ hβ hs).symm

theorem entry_integrable (S : Finset Site) : Integrable (a.entry hβ S)
    (Ramp.White.law (volumeLaw β Λ 0 σ₀) X) := a.log_integrable _ _ _

include a b c in
theorem excess_eq (hs : S ⊆ Λ) (hu : Disjoint D U) (hv : Disjoint D V) (hw : Disjoint U V) :
    excess (volumeLaw β Λ 0 σ₀) X (U.image Sum.inr) (labels S D) (V.image Sum.inr) =
      A.info B C G T := by
  let l := a.join b hu
  let r := a.join c hv
  let j := a.join (b.join c hw) (disjoint_union_right.mpr ⟨hu,hv⟩)
  let P := Ramp.White.law (volumeLaw β Λ 0 σ₀) X
  let W := A.join (B.join C)
  let F := A.difference B C G T
  have hm : Measurable F := A.difference_meas B C G T
  have hf : UsesPins T F := A.difference_pins B C G T
  have hd (p : Sample) : F (j.project p) =
      j.entry hβ S p + a.entry hβ S p - l.entry hβ S p - r.entry hβ S p := by
    simp only [F,Channel.difference,entry,j,l,r,project_join]
    rfl
  have hi : Integrable (F ∘ j.project) P := by
    have ht := (((j.entry_integrable σ₀ hβ S).add (a.entry_integrable σ₀ hβ S)).sub
      (l.entry_integrable σ₀ hβ S)).sub (r.entry_integrable σ₀ hβ S)
    exact ht.congr (ae_of_all _ fun p => (hd p).symm)
  have hj : Integrable F (W.joint G T).toMeasure := by
    have ht : Integrable id (P.map (F ∘ j.project)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        (hm.comp j.project_meas).aemeasurable).mpr hi
    have he : P.map (F ∘ j.project) = (W.joint G T).toMeasure.map F := j.projected_law σ₀ hβ hm hf
    rw [he] at ht
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp ht
  have hc : excess (volumeLaw β Λ 0 σ₀) X (U.image Sum.inr) (labels S D) (V.image Sum.inr) =
      j.fee σ₀ hβ S + a.fee σ₀ hβ S - l.fee σ₀ hβ S - r.fee σ₀ hβ S := by
    rw [j.fee_eq σ₀ hβ hs, a.fee_eq σ₀ hβ hs,l.fee_eq σ₀ hβ hs,r.fee_eq σ₀ hβ hs]
    simp only [excess,labels_join,image_union,union_comm (U.image Sum.inr) (labels S D),union_assoc]
  rw [hc,← A.compute_info B C G T hj,← j.integral_project σ₀ hβ hm hf]
  simp_rw [hd]
  have hi₁ := j.entry_integrable σ₀ hβ S
  have hi₂ := a.entry_integrable σ₀ hβ S
  have hi₃ := l.entry_integrable σ₀ hβ S
  have hi₄ := r.entry_integrable σ₀ hβ S
  have h₅ : Integrable (fun p => j.entry hβ S p + a.entry hβ S p) P := hi₁.add hi₂
  have h₆ : Integrable (fun p => j.entry hβ S p + a.entry hβ S p - l.entry hβ S p) P :=
    h₅.sub hi₃
  rw [integral_sub h₆ hi₄,integral_sub h₅ hi₃,integral_add hi₁ hi₂]
  rfl

end Layout

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

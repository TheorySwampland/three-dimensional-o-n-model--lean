module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Screen.Pair

/-! Disjoint substitutions commute inside a finite product, including the empty product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open SiteData (shadow)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H Z W : Field 2 → ℝ}
    {x : Point 2} {L : ℝ} {ι : Type}
local notation "μ₀" => μ.toMeasure

theorem Screened.product {I : Finset ι} {U : ι → Set Volume.Space}
    {X Y : ι → Field 2 → ℝ}
    (h : ∀ i ∈ I, Screened μ (U i) (X i) (Y i))
    (hd : (↑I : Set ι).PairwiseDisjoint U) :
    Screened μ (⋃ i ∈ I, U i) (∏ i ∈ I, X i) (∏ i ∈ I, Y i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Situated.screened ⟨⟨measurable_const,1,.of_forall fun _ => by simp⟩,measurable_const⟩
  | @insert i I hi ih =>
    have hsub : (↑I : Set ι) ⊆ ↑(insert i I : Finset ι) :=
      fun _ hj => mem_insert_of_mem hj
    have hsep : Disjoint (U i) (⋃ j ∈ I, U j) := by
      refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj => ?_
      exact hd (mem_insert_self ..) (hsub hj) (by rintro rfl; exact hi hj)
    rw [prod_insert hi,prod_insert hi]
    refine ((h i (mem_insert_self ..)).mul
      (ih (fun j hj => h j (hsub hj)) (fun j hj k hk => hd (hsub hj) (hsub hk))) hsep).mono ?_
    intro z hz
    rcases hz with hz|hz
    · exact Set.mem_iUnion₂.mpr ⟨i,mem_insert_self ..,hz⟩
    obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨j,hsub hj,hz⟩

theorem Markov.screened (h : Markov μ) (hl : 0 < L) (hx : Capped μ₀ X)
    (hu : Measurable[info (within x L)] X) :
    Screened μ (Metric.ball (Volume.center x) (2*L)) X (shadow μ X x L) := by
  have hle : L ≤ 2*L := by linarith only [hl]
  refine ⟨⟨hx,hu.mono (info_mono ?_) le_rfl⟩,
    ⟨hx.conditional (info_le _),stronglyMeasurable_condExp.measurable.mono (info_mono ?_) le_rfl⟩,?_⟩
  · intro z hz
    change Volume.center z ∈ Metric.ball (Volume.center x) (2*L)
    rw [Metric.mem_ball,Volume.dist_center]
    exact lt_of_le_of_lt hz ((half_lt_self hl).trans_le hle)
  · intro z hz
    change Volume.center z ∈ Metric.ball (Volume.center x) (2*L)
    rw [Metric.mem_ball,Volume.dist_center]
    exact hz.2.trans_le hle
  intro S H hd hH
  refine pair (h x L hl) hu (hH.2.mono (info_mono ?_) le_rfl) hx.mem hH.1.mem
  intro z hz
  have hb : Volume.center z ∉ Metric.ball (Volume.center x) (2*L) :=
    fun he => Set.disjoint_left.mp hd he hz
  rw [Metric.mem_ball,Volume.dist_center,not_lt] at hb
  exact hle.trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end

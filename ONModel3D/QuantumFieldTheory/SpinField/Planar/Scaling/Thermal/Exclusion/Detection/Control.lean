module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Inspection

/-! Probability of an incorrect active cluster count. The union is over
the four missing signs and the four possible colour-side pairs, independently
of the number of inspected bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Delete (Crossing miss)

variable {B K n m : ℕ} {e : Bool} {p : Wall.Pair}
  {μ : Measure Sample} {r : Bool → Inspection} {δ ε : ℝ}

/-- Each side is inspected in a finite series of protected subannuli. -/
def Fits (B K n : ℕ) (e : Bool) (r : Bool → Inspection) (m : ℕ) : Prop :=
  ∀ side, ∀ j < m, Slice (active B K n e)
    (start B K n e side) (stop B K n e side) ((r side).t j) ((r side).L j)

def allThree (r : Bool → Inspection) (m : ℕ) (a : Fin 2 × Bool) : Set Sample :=
  (r a.2).past a.1 m

theorem bad_subset (hg : Geometry p B K n) (hf : Fits B K n e r m)
    (hs : ∀ᵐ ω ∂μ, Coherent ω) :
    (Wall.four Prod.fst (record (active B K n e) (scale B K e) n))ᶜ ≤ᵐ[μ]
      (⋃ j, miss B K n j) ∪ (⋃ a, allThree r m a) := by
  filter_upwards [hs] with ω hω
  intro hbad
  by_contra hn
  have hc : ∀ k, Crossing B K n k ω := by
    intro k
    by_contra hk
    apply hn
    left
    refine Set.mem_iUnion.mpr ⟨(finTwoEquiv k.1, k.2), ?_⟩
    simpa only [miss, Set.mem_compl_iff, Set.mem_ofPred_eq, Equiv.symm_apply_apply, Prod.mk.eta]
      using hk
  apply hbad
  apply four_of_clear hg hω hc
  intro i side
  have ha : ω ∉ (r side).past i m := fun h => hn
    (.inr (Set.mem_iUnion.mpr ⟨(i,side), h⟩))
  rw [Inspection.mem_past] at ha
  push Not at ha
  obtain ⟨j,hj,h⟩ := ha
  exact ⟨_,_,hf side j hj,h⟩

private theorem four_cost {I : Type*} [Fintype I] {f : I → Set Sample}
    (hc : Fintype.card I = 4) (h : ∀ j, μ.real (f j) ≤ δ) :
    μ.real (⋃ j, f j) ≤ 4 * δ := by
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat]

theorem control [IsFiniteMeasure μ] (hg : Geometry p B K n) (hf : Fits B K n e r m)
    (hs : ∀ᵐ ω ∂μ, Coherent ω) (hm : μ.real Set.univ ≤ 9 / 8) (hε : 0 ≤ ε)
    (hd : ∀ j, μ.real (miss B K n j) ≤ δ)
    (hb : ∀ side, ∀ j < m, (r side).Both μ j)
    (he : ∀ side, ∀ j < m, (r side).Exchange μ j)
    (hx : ∀ side, ∀ j < m, ∀ i, (r side).Mix μ ε j i) :
    μ.real (Wall.four Prod.fst (record (active B K n e) (scale B K e) n))ᶜ ≤
      4 * δ + 4 * (2 * (3 / 4 : ℝ) ^ m + 4 * ε) := by
  have ha := measure_mono_ae (bad_subset hg hf hs)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) ha).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (four_cost (by decide) hd) (four_cost (by decide) ?_)))
  intro a
  exact (r a.2).decay hm hε (hb a.2) (he a.2) (fun j hj => hx a.2 j hj a.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end

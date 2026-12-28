module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Launch

/-! Transport the two even moment estimates from a single local
free comparison cube to the actual exterior. Only the first layer
of spins outside the update region is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Prediction (surround)
open NonGaussian (betaChi)
open Angle (signAverage evenLoss continuous_evenLoss)
open Collar (localLaw Dominates Estimates expansion expansion_pos expansion_le predictionFactor)

variable {ν μ π : State} {x : Site} {l d : ℕ} {A B M α C K : ℝ}

theorem even_change (hd : l ≤ d) (hl : 1 ≤ l)
    (h : Dominates π μ (move x (box (32*d))) M) (hm : 1 ≤ M)
    (he : EvenBounds ν μ μ x l d 2 A B) :
    EvenBounds ν μ π x l d 2 (M*A) (M*B) := by
  have hn : neighborhood (move x (box d)) ⊆ move x (box (32*d)) :=
    (surround x d).trans (cube_inside x (by omega))
  have hM := zero_le_one.trans hm
  refine ⟨⟨mul_nonneg hM he.nonneg.1,mul_nonneg hM he.nonneg.2⟩,?_,?_⟩
  · rw [mul_assoc M]
    refine h.power hm even_two (by decide) (continuous_evenLoss _ _ _ _) ?_ he.loss
    intro σ τ hs
    have hu : ∀ i ∈ neighborhood (move x (box d)) \ move x (box d), σ i = τ i :=
      fun i hi => hs i (hn (Finset.mem_sdiff.mp hi).1)
    have hv : ∀ i ∈ neighborhood (move x (box d)) \ move x (box d),
        turn (-1) σ i = turn (-1) τ i := by
      intro i hi
      simp only [turn,hu i hi]
    unfold evenLoss signAverage
    simp only [channel_on_boundary betaChi μ (cube_inside x hd) hu,
      channel_on_boundary betaChi μ (cube_inside x hd) hv]
  · rw [mul_assoc M]
    refine h.power hm even_two (by decide) (continuous_const.sub (continuous_fraction _ _ _ _))
      ?_ he.deficit
    intro σ τ hs
    have hu : ∀ i ∈ neighborhood (move x (box d)) \ move x (box d), σ i = τ i :=
      fun i hi => hs i (hn (Finset.mem_sdiff.mp hi).1)
    simp only [fraction,Collar.ground_on_boundary betaChi μ (cube_inside x hd) hu]

theorem even_local (a : Growth ν α C) (hK : 1 ≤ K)
    (h₁ : ∀ (o : Site) (l d : ℕ), 1 ≤ l → l ≤ d → FirstRate ν o l d K)
    (h₂ : SecondRate ν x l d K) (h : Estimates ν 2 A B)
    (hl : 1 ≤ l) (hs : 16*K^2*C ≤ (d:ℝ)/l)
    (hd : 128 * (expansion C K * l + 1) ≤ d) :
    EvenBounds ν (localLaw x d) (localLaw x d) x l d 2 (A*C^3)
      (predictionFactor C B K (expansion C K)) := by
  have hq := expansion_pos a.constant hK
  have hv : l ≤ expansion C K * l := Nat.le_mul_of_pos_left _ hq
  have hr : l ≤ d := by omega
  have hi : FreeReference ν (localLaw x d) (move x (box d)) :=
    FreeReference.local_box a.free x (hl.trans hr)
  have hw := (h₁ x l d hl hr).actual (localLaw x d) hr
  have ht := first_small a hl hr hs
  exact Collar.bounds a hl hq (expansion_le C K) (by omega) hi (by linarith only [hw,ht])
    (h₁ x l _ hl hv) h₂ even_two (by decide) h.nonneg.1 h.nonneg.2 (zero_le_one.trans hK)
    (h.square x l d hl (by omega)) (h.variation x _ d (by omega) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end

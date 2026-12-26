module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Offer

/-! The normalized position sum with one signed gain for all retained labels, at a fixed code. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test

open Finset

open MeasureTheory
open Resample (Chart)
open Box (ends shifted)
open Mirror.Insert (Rule)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Table.Partition (Within)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α] {Q : Chart Λ α}
  {e : Λ ↪ Tag f n} {H : Finset (Endpoint f n)} {l d J : ℕ} {C Y X : ℝ}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable [Zero α] {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)}

theorem Offer.point (h : Offer A g W l d r D Q e H X z) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l) (π : Finpartition (ends D))
    (ha : Block.Allowed π (Box.front z ∪ H) (ends (shifted f n))) :
    |run Q e z (fun y => Block.term i j ν π (place A.p (A.w ∘ r) y))| ≤
      X * ∏ P ∈ (Bundle.join (h.plan.active π)).parts,
        Bundle.price i j ν l W Y (Box.front z ∪ H) (ends (shifted f n)) (place A.p (A.w ∘ r) z) P := by
  have he := h.plan.signed_le hr hI hS hj ha hn
    (show 2 * #(ends D) ≤ d by rw [Box.card_ends]; omega) hd' h.cost
  rw [Bundle.signed, Box.card_ends] at he
  rw [h.sum]
  refine he.trans ?_
  rw [h.reset]
  exact mul_le_mul_of_nonneg_right h.bonus (prod_nonneg fun _ _ => Bundle.price_nonneg hI.y _ _ _ _)

theorem term_sum (hf : Box.Fiber A K W r D u Z) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l)
    (hh : Front H) (hx : 0 ≤ X) (he : ∀ z ∈ Z, Nonempty (Offer A g W l d r D Q e H X z))
    (π : Finpartition (ends D)) (hc : ∀ P ∈ π.parts, ¬ Within group P) :
    ∑ z ∈ Z, |run Q e z (fun y => Block.term i j ν π (place A.p (A.w ∘ r) y))| ≤
      X * (Box.rate l W C Y ^ #D * Mixed.volume W ^ #(D ∩ shifted f n)) := by
  have hv := Box.volume_nonneg W
  have hrate := Box.rate_nonneg l W C Y
  rcases Z.eq_empty_or_nonempty with hZ | ⟨z,hz⟩
  · rw [hZ,sum_empty]
    positivity
  obtain ⟨h₀⟩ := he z hz
  have hu (a : Fin f) : (u (.inl a)).2.2 = 0 :=
    (hf.shift hz _).symm.trans (Box.no_shift (hf.domain z hz) a)
  have ha := hf.determines (U := Box.front u ∪ H) true fun a =>
    mem_union_left _ (by simp [Box.mem_front,hu])
  have hb := hf.determines (U := (Box.front u ∪ H)ᶜ) false fun a => by
    simp [Box.mem_front,hu,hh a]
  have hp (y) (hy : y ∈ Z) :
      |run Q e y (fun t => Block.term i j ν π (place A.p (A.w ∘ r) t))| ≤
        X * ∏ P ∈ (Bundle.join (h₀.plan.active π)).parts,
          Bundle.price i j ν l W Y (Box.front u ∪ H) (ends (shifted f n)) (place A.p (A.w ∘ r) y) P := by
    obtain ⟨h⟩ := he y hy
    rw [← Box.same_front (hf.domain y hy) (hf.fixed y hy)]
    exact h.point hr hI hS hj hn hd hd' π (allowed (Box.no_shift (hf.domain y hy)) hh hc)
  have ht := Bundle.dominated hI (by rw [Box.card_ends]; omega) (Bundle.join (h₀.plan.active π))
    ha hb hf.injective (o := place A.p (A.w ∘ r) (fun a => Box.unpack A.p W a (u a)))
    (fun y hy => Box.place_box hI.w (hf.fixed y hy) _) hp
  rw [Mixed.bill, Box.card_ends, Box.card_shifted,mul_comm 2 #D,mul_comm 2 #(D ∩ shifted f n),
    pow_mul,pow_mul,← mul_pow,← mul_pow] at ht
  exact le_of_sq_le_sq ht (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Sum.Term
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Box.Bound

/-! After the gains are removed, only the ordinary two-sided position sum remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

variable {B f n : ℕ} {A : Layout B f} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z u : Tag f n → Mark}
  {Z : Finset (Tag f n → Mark)} {a : ℕ}

theorem term_sum (hf : Box.Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hs : Size l (R/W)) (hI : Block.Input i j ν (l^4) W g C Y) (hm : Marked i j ν l W R g Y)
    (hd : 2 * #D ≤ l) (π : Finpartition (ends D)) (hc : ∀ P ∈ π.parts, ¬ Within group P)
    (hp : ∀ z ∈ Z, Spread R W (place A.p (A.w ∘ r) z) π a) :
    ∑ z ∈ Z, |Block.term i j ν π (place A.p (A.w ∘ r) z)| * bonus (R/W)^a ≤
      Box.rate (l^4) W C Y ^ #D * Mixed.volume W ^ #(D ∩ shifted f n) := by
  have hr := Box.rate_nonneg (l^4) W C Y
  have hv := Box.volume_nonneg W
  rcases Z.eq_empty_or_nonempty with hZ | ⟨z,hz⟩
  · rw [hZ,sum_empty]
    positivity
  have hu (e : Fin f) : (u (.inl e)).2.2 = 0 :=
    (hf.shift hz _).symm.trans (Box.no_shift (hf.domain z hz) e)
  have ha := Box.allowed hu hc
  have he := hf.determines (U := Box.front u) true (by intro e; simp [Box.mem_front,hu])
  have ht := hf.determines (U := (Box.front u)ᶜ) false (by intro e; simp [Box.mem_front,hu])
  have hd' := (Box.card_ends D).trans_le hd
  have hl : l ≤ l^4 := le_self_pow₀ (by have := hs.base; omega) (by decide)
  have ho (z) (hz : z ∈ Z) : Block.Gap (ends D) (Box.front u) A.p g (place A.p (A.w ∘ r) z) := by
    rw [← Box.same_front (hf.domain z hz) (hf.fixed z hz)]
    exact Box.gap h (hf.domain z hz)
  refine (sum_le_sum fun z hz => hm.term hs hI hd' ha (ho z hz) (hp z hz)).trans ?_
  have hb := Bundle.position_sum hI (hd'.trans hl) π he ht hf.injective
    (o := place A.p (A.w ∘ r) (fun l => Box.unpack A.p W l (u l)))
    fun y hy => Box.place_box hI.w (hf.fixed y hy) _
  rw [Mixed.bill,Box.card_ends,Box.card_shifted,mul_comm 2 #D,mul_comm 2 #(D ∩ shifted f n),
    pow_mul,pow_mul,← mul_pow] at hb
  exact le_of_sq_le_sq hb (by unfold Box.rate at *; positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

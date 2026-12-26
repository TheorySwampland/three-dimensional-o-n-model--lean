module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Fiber
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergencePair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelSwitch

/-! Number every copy of every edge of a prescribed multiplicity table.
Forgetting the numbering recovers the two original colored currents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram
open XY.Current.Label
open Arrow (Pair Fiber merge)

variable {E : Type} {n : E → ℕ}

abbrev Sheet (n : E → ℕ) := ∀ e, Tape (n e)

def labels (w : Sheet n) (e : E) : BondTape := ⟨n e, w e⟩

theorem labels_injective : Function.Injective (labels (n := n)) := by
  intro w w' h
  exact funext fun e => sigma_mk_injective (β := Tape) (i := n e) (congrFun h e)

theorem of_length (n : E → ℕ) (x : E → BondTape) (h : ∀ e, (x e).1 = n e) :
    ∃ w : Sheet n, labels w = x := by
  have h₁ (e : E) : ∃ t : Tape (n e), (⟨n e, t⟩ : BondTape) = x e := by
    rw [← h e]
    exact ⟨(x e).2, rfl⟩
  choose w hw using h₁
  exact ⟨w, funext hw⟩

def decode (w : Sheet n) : Fiber n :=
  ⟨(readCounts .red (labels w), readCounts .blue (labels w)),
    funext fun e => readCounts_total (labels w) e⟩

abbrev Numbering (z : Fiber n) := ∀ e, Fibre (joint z.val.1 z.val.2 e)

open scoped Classical in
theorem card_decode [Fintype E] (z : Fiber n) :
    Fintype.card {w : Sheet n // decode w = z} = Fintype.card (Numbering z) := by
  have h (w : {w : Sheet n // decode w = z}) (e : E) :
      ∃ t : Fibre (joint z.val.1 z.val.2 e), tag t = labels w.val e := by
    rw [← Set.mem_range, mem_range_tag]
    have he := joint_readCounts (labels w.val) e
    change joint (decode w.val).val.1 (decode w.val).val.2 e = _ at he
    rw [w.property] at he
    exact he.symm
  choose f hf using h
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y he
    refine Subtype.ext (labels_injective (funext fun e => ?_))
    rw [← hf x, ← hf y, he]
  · intro t
    have ht (e : E) : (tag (t e)).1 = n e :=
      (sum_joint z.val.1 z.val.2 e).trans (congrFun z.property e)
    obtain ⟨w, hw⟩ := of_length n (fun e => tag (t e)) ht
    have hw' : decode w = z := by
      apply Subtype.ext
      change (readCounts .red (labels w), readCounts .blue (labels w)) = z.val
      rw [hw, readCounts_red_tag, readCounts_blue_tag]
    refine ⟨⟨w, hw'⟩, funext fun e => tag_injective ?_⟩
    exact (hf ⟨w, hw'⟩ e).trans (congrFun hw e)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end

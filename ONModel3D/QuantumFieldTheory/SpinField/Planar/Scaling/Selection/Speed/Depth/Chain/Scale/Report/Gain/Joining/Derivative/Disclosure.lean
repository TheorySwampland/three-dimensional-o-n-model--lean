module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal

/-! Read an annular conditional discrepancy on an arbitrary private table, even when the reported letter forgets the intermediate observations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Reference Carrier
open Meet.Reading (project)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical

private theorem conditional_unit {X A Y : Type} [Fintype X] (p : Law X) (f : X → Y)
    (a : X → A) (x : X) (b : A) : 0 ≤ Trace.conditional univ p.mass f a (f x) b := by
  unfold Trace.conditional
  exact div_nonneg (sum_nonneg fun i _ => (p.positive i).le)
    (sum_nonneg fun i _ => (p.positive i).le)

theorem total_cost {X Y Z A : Type} [Fintype X] [Fintype A] (p : Law X)
    (f : X → Y) (a : X → A) (g : Y → Z) : Trace.cost univ p.mass f a g ≤ 2 := by
  have ht {Y : Type} (u : X → Y) (x : X) :=
    Trace.conditional_total (p := p.mass) (fun z _ => p.positive z)
      (mem_image_of_mem u (mem_univ x)) a
  refine (sum_le_sum (g := fun x => p.mass x * 2) fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (p.positive x).le).trans_eq ?_
  · refine (sum_le_sum (g := fun b => Trace.conditional univ p.mass f a (f x) b +
      Trace.conditional univ p.mass (g ∘ f) a ((g ∘ f) x) b) fun b _ => ?_).trans_eq ?_
    · simpa only [abs_of_nonneg (conditional_unit p f a x b),
        abs_of_nonneg (conditional_unit p (g ∘ f) a x b)] using!
        abs_sub (Trace.conditional univ p.mass f a (f x) b)
          (Trace.conditional univ p.mass (g ∘ f) a ((g ∘ f) x) b)
    rw [sum_add_distrib,ht,ht,one_add_one_eq_two]
  rw [← sum_mul,p.total,one_mul]

variable {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N n m : ℕ} {q : Letters A} {p : Law (Word X N)} {b : X → A} {E : ℝ}

theorem splice (hq : Trace.Strict q)
    (h : Passage.Presents p.mass (fun x => b ∘ x) q)
    (hm : m ≤ n) (hn : n ≤ N) (he : 2 ≤ E ∨
      Deep p.mass (Shield.coarse b) 0 m n E) :
    discrepancy q (Critical.Cut.box_subset hn) (box m) ≤ E := by
  have hw := Critical.Cut.box_subset hn
  have hi := Critical.Cut.box_subset hm
  rw [← h.cost hq hw hi]
  rcases he with hh | hh
  · exact (total_cost p _ _ _).trans hh
  apply hh
  rw [Trace.window,Trace.window,Carrier.Tier.move_zero,Carrier.Tier.move_zero]
  constructor
  · intro x y hx
    funext i
    exact congrArg b (hx _ i.property (hw (hi i.property)))
  · intro x y hx j hj _
    exact congrFun hx ⟨j,hj⟩
  · intro x y _ hx
    funext i
    exact hx _ i.property (hw (mem_sdiff.mp i.property).1)
  intro x y hx hy
  funext i
  obtain ⟨hN,hI⟩ := mem_sdiff.mp i.property
  by_cases hW : i.val ∈ box n
  · exact congrFun hx ⟨i.val,mem_sdiff.mpr ⟨hW,hI⟩⟩
  exact congrArg b (hy _ hW hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end

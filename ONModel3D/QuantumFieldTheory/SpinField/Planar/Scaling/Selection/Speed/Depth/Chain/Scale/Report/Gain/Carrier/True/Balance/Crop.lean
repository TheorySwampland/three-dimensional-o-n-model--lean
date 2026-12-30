module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Account

/-! Restrict a record to a translated subregion and reset its origin.
Independent transitions commute with this restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

variable {U : Type} [Fintype U] {W : Finset Site} {v z : Site}
    {p : Law (↥V → F)} {q : Law (↥W → F)} {K : F → Law C}

def atSite (h : move z W ⊆ V) (i : ↥W) : ↥V :=
  ⟨z+i.val,h ((mem_move z i.val).mpr i.property)⟩

theorem atSite_inj (h : move z W ⊆ V) : Function.Injective (atSite h) := by
  intro i j he
  exact Subtype.ext (add_left_cancel (congrArg Subtype.val he : z+i.val = z+j.val))

def crop (h : move z W ⊆ V) (x : ↥V → F) : ↥W → F := x ∘ atSite h

private theorem back (h : move z W ⊆ V) (i : ↥W)
    (hi : (atSite h i).val ∈ move z W) :
    (moveIndex z W).symm ⟨(atSite h i).val,hi⟩ = i :=
  (moveIndex z W).symm_apply_apply i

theorem prod_select (h : move z W ⊆ V) (g : ↥V → ↥W → ℝ) :
    (∏ i : ↥V, if hi : i.val ∈ move z W then g i ((moveIndex z W).symm ⟨i.val,hi⟩) else 1) =
      ∏ j : ↥W, g (atSite h j) j := by
  symm
  refine prod_of_injOn (atSite h) (atSite_inj h).injOn
    (fun _ _ => mem_coe.mpr (mem_univ _)) (fun i _ hi => ?_) (fun j _ => ?_)
  · refine dite_eq_right fun he => ?_
    obtain ⟨a,ha,heq⟩ := mem_map.mp he
    exact hi ⟨⟨a,ha⟩,mem_coe.mpr (mem_univ _),Subtype.ext heq⟩
  · have hj : (atSite h j).val ∈ move z W := (mem_move _ _).mpr j.property
    rw [dite_eq_left hj,back]

theorem prod_crop (h : move z W ⊆ V) (f : ↥V → ℝ) :
    (∏ i : ↥V with i.val ∈ move z W, f i) = ∏ j : ↥W, f (atSite h j) := by
  rw [prod_filter]
  exact prod_select h fun i _ => f i

omit [Fintype F] in
theorem batch_crop (h : move z W ⊆ V) (K : F → Law C) (x : ↥V → F) :
    Image (batch K x) (batch K (crop h x)) (crop h) := by
  intro y
  let g (i : ↥V) (c : C) : ℝ := if hi : i.val ∈ move z W then
    (if c = y ((moveIndex z W).symm ⟨i.val,hi⟩) then 1 else 0) else 1
  have he (u : ↥V → C) : ∏ i, g i (u i) = if crop h u = y then 1 else 0 := by
    refine Eq.trans (prod_select h (fun i j => if u i = y j then 1 else 0)) ?_
    exact indicator_product (crop h u) y
  have hv (i : ↥V) : (K (x i)).mean (g i) =
      if hi : i.val ∈ move z W then (K (x i)).mass (y ((moveIndex z W).symm ⟨i.val,hi⟩)) else 1 := by
    by_cases hi : i.val ∈ move z W
    · simp [Law.mean,g,hi]
    simpa only [g,dite_eq_right hi] using (K (x i)).mean_const 1
  calc
    _ = (batch K x).mean (fun u => ∏ i, g i (u i)) := by
      simp only [Meet.Prefix.collect,Law.mean,he,sum_filter,mul_ite,mul_one,mul_zero]
      exact sum_congr rfl fun a _ => by by_cases hx : crop h a = y <;> simp [hx]
    _ = ∏ i, (K (x i)).mean (g i) := Law.array_factor (fun i => K (x i)) g
    _ = _ := by
      rw [prod_congr rfl fun i _ => hv i]
      exact prod_select h fun i j => (K (x i)).mass (y j)

variable {h : move z W ⊆ V}

theorem Image.batch_crop (hp : Image p q (crop (z := z) h)) (K : F → Law C) :
    Image (p.bind (batch K)) (q.bind (batch K)) (crop h) := by
  refine Image.of_mean fun f => ?_
  rw [p.bind_mean,q.bind_mean,← hp.mean]
  exact congrArg p.mean (funext fun x => (Balance.batch_crop h K x).mean f)

theorem Image.tape_crop (hp : Image p q (crop (z := z) h)) (K : F → Law C) :
    Image (tape p K) (tape q K) (crop h) := by
  refine Image.of_mean fun f => ?_
  rw [tape_mean,tape_mean,← hp.mean]
  exact congrArg p.mean (funext fun x => (Balance.batch_crop h K x).mean (fun y => f (weave (crop h x) y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

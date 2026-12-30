module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Account

/-! Evaluate a likelihood ratio on the full later history and a selected
set of fine coordinates. The later private factors cancel exactly. -/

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

open MeasureTheory

variable {U : Type} [Fintype U]

section
variable {X Y : Type} [Fintype X]

theorem weight_indicator (p : Law X) (u : X → Y) (x : X) :
    weight p u x = p.mean (fun y => if u y = u x then 1 else 0) := by
  simp only [Law.mean,weight,Meet.Prefix.collect,sum_filter,mul_ite,mul_one,mul_zero]

end

def marked (S : Finset Site) (i : Site) (x : F × U) : Option F × U :=
  (if i ∈ S then some x.1 else none,x.2)

def keep (S : Finset Site) (x : ↥V → F × U) (i : ↥V) := marked S i.val (x i)

omit [Fintype A] [Fintype F] [Fintype U] in
theorem keep_sees (S : Finset Site) (b : U → A) :
    Sees (keep (V := V) (F := F) S) (lastWord b) :=
  fun _ _ h => funext fun i => congrArg (fun z : Option F × U => b z.2) (congrFun h i)

omit [Fintype F] [Fintype U] in
private theorem mark_product (S : Finset Site) (x y : ↥V → F × U)
    [Decidable (keep S y = keep S x)] :
    (if keep S y = keep S x then (1:ℝ) else 0) =
      ∏ i, if marked S i.val (y i) = marked S i.val (x i) then (1:ℝ) else 0 := by
  by_cases h : keep S y = keep S x
  · rw [ite_eq_left h]
    exact (prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

variable {J : F → Law U} {K : F → Law C} {a : U → C} {r : U → ℝ}

omit [Fintype F] in
private theorem marked_mass (h : ∀ f u, (J f).mass u = (K f).mass (a u) * r u)
    (S : Finset Site) (i : Site) (x : F × U) (f : F) :
    ((J f).mean fun u => if marked S i (f,u) = marked S i x then 1 else 0) =
      (if i ∈ S then (if f = x.1 then 1 else 0) else (K f).mass (a x.2)) *
      (if i ∈ S then (J x.1).mass x.2 else r x.2) := by
  by_cases hi : i ∈ S
  · by_cases he : f = x.1 <;> simp [marked,hi,Law.mean,he]
  simp [marked,hi,Law.mean,h]

theorem keep_weight (h : ∀ f u, (J f).mass u = (K f).mass (a u) * r u)
    (p : Law (↥V → F)) (S : Finset Site) (x : ↥V → F × U) :
    weight (tape p J) (keep S) x =
      mixedMass p K (Prod.fst ∘ x) (a ∘ Prod.snd ∘ x) S *
        ∏ i, if i.val ∈ S then (J (x i).1).mass (x i).2 else r (x i).2 := by
  rw [weight_indicator,tape_mean,mixedMass,← p.mean_mul_const]
  refine congrArg p.mean (funext fun w => ?_)
  simp only [mark_product,weave]
  rw [← prod_mul_distrib]
  refine Eq.trans (Law.array_factor (fun i : ↥V => J (w i)) (fun i u =>
    if marked S i.val (w i,u) = marked S i.val (x i) then (1:ℝ) else 0)) ?_
  exact prod_congr rfl fun i _ => marked_mass h S i.val (x i) (w i)

theorem keep_score (h : ∀ f u, (J f).mass u = (K f).mass (a u) * r u)
    (p q : Law (↥V → F)) (S : Finset Site) (x : ↥V → F × U) :
    score (tape p J) (tape q J) (keep S) x =
      log (mixedMass p K (Prod.fst ∘ x) (a ∘ Prod.snd ∘ x) S) -
      log (mixedMass q K (Prod.fst ∘ x) (a ∘ Prod.snd ∘ x) S) := by
  have he := weight_pos (tape p J) (keep S) x
  rw [keep_weight h] at he
  rw [score,keep_weight h,keep_weight h,mul_div_mul_right _ _ (right_ne_zero_of_mul he.ne'),
    Real.log_div (mixedMass_pos ..).ne' (mixedMass_pos ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

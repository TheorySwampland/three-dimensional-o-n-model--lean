module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Disclosure

/-! Decompose a masked history score into scores of the active reports.
The two endpoint alphabets are kept through the composition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics
open Recovery.Letter (Word Sensor)
open Tier (Route coarse duo)
open scoped Classical

variable {X F C A U : Type} [Fintype X] [Fintype F] [Fintype C] [Fintype A] [Fintype U]
    {N L : ℕ} {D : Sensor X 0 L} {P : Sensor F 0 L} {δ : ℝ}
    {p q : Law (Word X N)} {K : F → Law U} {b : U → A} {G : Book F U}

theorem branch_weight (p : Law (Word F N)) (K : F → Law C)
    (S : Finset Site) (x : Word (F × C) N) :
    weight (tape p K) (chart (branch Prod.fst Prod.snd S)) x =
      mixedMass p K (Prod.fst ∘ x) (Prod.snd ∘ x) S := by
  rw [weight_indicator,tape_mean,mixedMass]
  refine congrArg p.mean (funext fun w => ?_)
  let g (i : ↥(box N)) (u : C) : ℝ :=
    if branch Prod.fst Prod.snd S i.val (w i,u) = branch Prod.fst Prod.snd S i.val (x i)
    then 1 else 0
  have he (u : Word C N)
      [Decidable (chart (branch Prod.fst Prod.snd S) (weave w u) =
        chart (branch Prod.fst Prod.snd S) x)] :
      (if chart (branch Prod.fst Prod.snd S) (weave w u) =
        chart (branch Prod.fst Prod.snd S) x then 1 else 0) = ∏ i, g i (u i) := by
    by_cases h : chart (branch Prod.fst Prod.snd S) (weave w u) =
        chart (branch Prod.fst Prod.snd S) x
    · rw [ite_eq_left h]
      symm
      refine prod_eq_one fun i _ => ?_
      unfold g
      rw [ite_eq_left (show branch Prod.fst Prod.snd S i.val (w i,u i) =
        branch Prod.fst Prod.snd S i.val (x i) from congrFun h i)]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    symm
    refine prod_eq_zero (mem_univ i) ?_
    unfold g
    exact ite_eq_right hi
  simp only [he]
  refine (Law.array_factor (fun i => K (w i)) g).trans ?_
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ S
  · by_cases hx : w i = (x i).1 <;> simp [g,branch,hi,hx]
  simp [g,branch,hi,Law.mean]

theorem branch_score (p q : Law (Word F N)) (K : F → Law C)
    (S : Finset Site) (x : Word (F × C) N) :
    score (tape p K) (tape q K) (chart (branch Prod.fst Prod.snd S)) x =
      page K (box N) p x (box N) S - page K (box N) q x (box N) S := by
  rw [score,branch_weight,branch_weight,Real.log_div (mixedMass_pos ..).ne' (mixedMass_pos ..).ne',
    page,page,restrictedMass_all,restrictedMass_all]

inductive Folio (D : Sensor X 0 L) (δ : ℝ) (p q : Law (Word X N)) :
    ∀ {F A : Type}, (X → F) → (X → A) → ℕ → (Finset Site → Word X N → ℝ) → Prop
  | nil {F : Type} (a : X → F) : Folio D δ p q a a 0 0
  | cons {F C A : Type}
      [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      {P : Sensor F 0 L} {Q : Sensor C 0 L} {a : X → F} {c : X → C} {b : X → A}
      {n : ℕ} {f g : Finset Site → Word X N → ℝ}
      (ha : Reads D P a) (hc : Reads D Q c) (hm : Tier.Masks P Q δ)
      (tail : Folio D δ p q c b n f)
      (he : ∀ S x, g S x = score p q (chart (branch a c S)) x + f S x) :
      Folio D δ p q a b (n+1) g

theorem Reads.chain {π : X → F} {Q : Sensor C 0 L} {a : F → C}
    (h : Reads D P π) (h' : Reads P Q a) : Reads D Q (a ∘ π) :=
  fun σ i g => (h σ i (g ∘ a)).trans (h' σ i g)

theorem branch_pull {K : F → Law C} {u v : Law (Word F N)} {a : X → F} {c : X → C}
    (hp : Image p (tape u K) (terminal fun x => (a x,c x)))
    (hq : Image q (tape v K) (terminal fun x => (a x,c x))) (S : Finset Site) (x : Word X N) :
    score p q (chart (branch a c S)) x =
      page K (box N) u (fun i => (a (x i),c (x i))) (box N) S -
        page K (box N) v (fun i => (a (x i),c (x i))) (box N) S :=
  (hp.score_pull hq (chart (branch Prod.fst Prod.snd S)) x).trans (branch_score ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

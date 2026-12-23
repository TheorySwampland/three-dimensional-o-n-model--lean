module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Walk
public import Mathlib.Data.List.Permutation

/-! A clock of the whole chain is the sum over all places where its mark can be inserted. Repeating this for a list of clocks gives every order of the marks exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F H : Reading I} {φ ψ : I → ℝ≥0∞} {Φ Ψ : I → Reading I} {u x : I}

/-- The clock of one hop is read by one more hop in front of it. -/
theorem hop_lag (φ ψ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) (u : I) (q : I → ℝ) :
    hop g ψ (fun y s => lag φ q s * Φ y s) u q = hop g φ (hop g ψ Φ) u q := by
  have hs (y : I) : act (bare g u y) (fun s => lag φ q s * Φ y s) q =
      ∑ x, φ x * act (bare g u x) (act (bare g x y) (Φ y)) q := by
    have hm (x : I) : Measurable (spend x (q x) (Φ y)) := measurable_spend _ _ (hΦ y)
    have hh (s : I → ℝ) : lag φ q s * Φ y s = ∑ x, φ x * spend x (q x) (Φ y) s := by
      simp only [lag,spend,Finset.sum_mul,mul_assoc]
    simp only [hh]
    rw [act_sum _ _ (fun x _ => (hm x).const_mul _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [act_scale _ (hm x),act_reverse g u x (measurable_act _ (hΦ y)),
      Signed.two_legs g u y x (hΦ y)]
    rfl
  have hr (x : I) : act (bare g u x) (hop g ψ Φ x) q =
      ∑ y, ψ y * act (bare g u x) (act (bare g x y) (Φ y)) q := by
    unfold hop
    rw [act_sum (bare g u x) Finset.univ (f := fun y s => ψ y * act (bare g x y) (Φ y) s)
      (fun y _ => (measurable_act _ (hΦ y)).const_mul _)]
    exact Finset.sum_congr rfl fun y _ => act_scale _ (measurable_act _ (hΦ y)) _ _
  rw [hop,hop]
  simp only [hs,hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_left_comm ..

/-- A constant reading at the end of a chain. -/
def stop (f : I → ℝ≥0∞) (F : Reading I) : I → Reading I := hop g f fun _ => F

theorem measurable_stop (f : I → ℝ≥0∞) (hF : Measurable F) (u : I) :
    Measurable (stop g f F u) := measurable_hop g f (fun _ => hF) u

omit [Fintype I] [DecidableEq I] in
theorem measurable_row {K : Type*} (L : List K) {R : K → Reading I}
    (hR : ∀ k, Measurable (R k)) : Measurable fun r => (L.map fun k => R k r).sum := by
  induction L with
  | nil => exact measurable_const
  | cons k L ih => exact (hR k).add ih

omit [DecidableEq I] in
theorem measurable_weigh (φ : I → ℝ≥0∞) (q : I → ℝ) (hF : Measurable F) :
    Measurable fun s => lag φ q s * F s := (measurable_lag φ q).mul hF

theorem hop_list {K : Type*} (φ : I → ℝ≥0∞) (L : List K) {Φ : K → I → Reading I}
    (hΦ : ∀ k u, Measurable (Φ k u)) (u : I) (q : I → ℝ) :
    hop g φ (fun y r => (L.map fun k => Φ k y r).sum) u q =
      (L.map fun k => hop g φ (Φ k) u q).sum := by
  induction L with
  | nil => simp [hop,Marks.act_zero]
  | cons k L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (congrFun (hop_add g φ (hΦ k) (fun y r => (L.map fun k => Φ k y r).sum) u) q).trans
      (congrArg (hop g φ (Φ k) u q + ·) ih)

/-- One more clock before the last mark is inserted at every place before that mark. -/
theorem walk_lag (φ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞)
    (hF : ∀ u, Measurable (Φ u))
    (u : I) (hq : 0 ≤ q) :
    walk g l (hop g f fun z s => lag φ q s * Φ z s) u q =
      ((List.permutations'Aux φ l).map fun m => walk g m (hop g f Φ) u q).sum := by
  induction l generalizing u q with
  | nil =>
    simp only [List.permutations'Aux,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact hop_lag g φ f hF u q
  | cons ψ l ih =>
    have hS (m : List (I → ℝ≥0∞)) (y : I) : Measurable (walk g m (hop g f Φ) y) :=
      measurable_walk g m (measurable_hop g f hF) y
    have hf (y : I) (r : I → ℝ) (hr : 0 ≤ r) (hu : r ≤ q) :
        walk g l (hop g f fun z s => lag φ q s * Φ z s) y r =
          lag φ q r * walk g l (hop g f Φ) y r +
            ((List.permutations'Aux φ l).map fun m => walk g m (hop g f Φ) y r).sum := by
      rw [← ih y hr]
      have he : walk g l (hop g f fun z s => lag φ q s * Φ z s) y r =
          walk g l (fun z s => lag φ q r * hop g f Φ z s +
            hop g f (fun z s => lag φ r s * Φ z s) z s) y r := by
        refine walk_congr g l hr (fun z s hs ht => ?_) y
        have h := congrFun (hop_add g f (Φ := fun z s => lag φ q r * Φ z s)
          (fun z => (hF z).const_mul _) (fun z s => lag φ r s * Φ z s) z) s
        rw [hop_scale g f hF] at h
        refine Eq.trans ?_ h
        refine hop_congr g hs (fun y t _ ht' => congrArg (f y * ·) ?_)
          (fun z => measurable_weigh φ q (hF z))
          (fun z => ((hF z).const_mul _).add (measurable_weigh φ r (hF z))) z
        exact (congrArg (· * Φ y t) (lag_add φ hu (ht'.trans ht))).trans (add_mul ..)
      rw [he,walk_add g l (fun z => (measurable_hop g f hF z).const_mul _) _ y,
        walk_scale g l (measurable_hop g f hF)]
    have hc : walk g (ψ :: l) (hop g f fun z s => lag φ q s * Φ z s) u q =
        hop g ψ (fun y r => lag φ q r * walk g l (hop g f Φ) y r +
          ((List.permutations'Aux φ l).map fun m => walk g m (hop g f Φ) y r).sum) u q :=
      hop_congr g hq (fun y r hr hu => congrArg (ψ y * ·) (hf y r hr hu))
        (measurable_walk g l (measurable_hop g f fun z => measurable_weigh φ q (hF z)))
        (fun y => (measurable_weigh φ q (hS l y)).add (measurable_row _ fun m => hS m y)) u
    have ha := congrFun (hop_add g ψ (Φ := fun y r => lag φ q r * walk g l (hop g f Φ) y r)
      (fun y => measurable_weigh φ q (hS l y))
      (fun y r => ((List.permutations'Aux φ l).map fun m => walk g m (hop g f Φ) y r).sum) u) q
    refine hc.trans (ha.trans ?_)
    rw [hop_lag g φ ψ (hS l),hop_list g ψ _ hS,List.permutations'Aux,List.map_cons,List.sum_cons,
      List.map_map]
    rfl

/-- One more clock at the end of a chain is inserted at every place. -/
theorem chain_lag (φ : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞) (hF : Measurable F)
    (u : I) (hq : 0 ≤ q) :
    walk g l (stop g f fun s => lag φ q s * F s) u q =
      ((List.permutations'Aux φ l).map fun m => walk g m (stop g f F) u q).sum :=
  walk_lag g φ l f (fun _ => hF) u hq

/-- The product of the clocks in a list. -/
def tally (l : List (I → ℝ≥0∞)) (q r : I → ℝ) : ℝ≥0∞ := (l.map fun φ => lag φ q r).prod

omit [DecidableEq I] in
theorem measurable_tally (l : List (I → ℝ≥0∞)) (q : I → ℝ) : Measurable (tally l q) := by
  unfold tally
  induction l with
  | nil => exact measurable_const
  | cons φ l ih => simpa only [List.map_cons,List.prod_cons] using measurable_weigh φ q ih

theorem sum_bind {K L : Type*} (l : List K) (f : K → List L) (h : L → ℝ≥0∞) :
    ((l.flatMap f).map h).sum = (l.map fun x => ((f x).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- Several clocks before one mark are inserted in every order before that mark. -/
theorem hop_tally (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞) (hF : ∀ u, Measurable (Φ u)) (u : I)
    (hq : 0 ≤ q) :
    hop g f (fun y s => tally l q s * Φ y s) u q =
      ((List.permutations' l).map fun m => walk g m (hop g f Φ) u q).sum := by
  induction l generalizing Φ with
  | nil => simp [tally,walk]
  | cons φ l ih =>
    have he : (fun y s => tally (φ :: l) q s * Φ y s) = fun y s => tally l q s * (lag φ q s * Φ y s) :=
      funext fun y => funext fun s => by
        rw [tally,List.map_cons,List.prod_cons,mul_comm (lag φ q s),mul_assoc];rfl
    rw [he,ih fun y => measurable_weigh φ q (hF y),List.permutations',sum_bind]
    congr 1
    exact List.map_congr_left fun m _ => walk_lag g φ m f hF u hq

/-- A product of clocks is the sum over all orders of its marks. -/
theorem stop_tally (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞) (hF : Measurable F) (u : I)
    (hq : 0 ≤ q) :
    stop g f (fun s => tally l q s * F s) u q =
      ((List.permutations' l).map fun m => walk g m (stop g f F) u q).sum := by
  induction l generalizing F with
  | nil => simp [tally,walk]
  | cons φ l ih =>
    have he : (fun s => tally (φ :: l) q s * F s) = fun s => tally l q s * (lag φ q s * F s) :=
      funext fun s => by rw [tally,List.map_cons,List.prod_cons,mul_comm (lag φ q s),mul_assoc];rfl
    rw [he,ih (measurable_weigh φ q hF),List.permutations',sum_bind]
    congr 1
    exact List.map_congr_left fun m _ => chain_lag g φ m f hF u hq

/-- The same sum over the standard list of permutations. -/
theorem stop_permutations (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞) (hF : Measurable F) (u : I)
    (hq : 0 ≤ q) :
    stop g f (fun s => tally l q s * F s) u q =
      (l.permutations.map fun m => walk g m (stop g f F) u q).sum := by
  rw [stop_tally g l f hF u hq]
  exact ((List.permutations_perm_permutations' l).symm.map _).sum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Insert

/-! Read a marked chain from its other end. Path operators commute, so the order of the marks is reversed and the two end windows are exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F H : Reading I} {φ ψ α f : I → ℝ≥0∞} {Φ Ψ : I → Reading I} {u x : I}

theorem act_hop (b : Kernel I) (φ : I → ℝ≥0∞) (hΦ : ∀ u, Measurable (Φ u)) (u : I) :
    act b (hop g φ Φ u) = hop g φ (fun y => act b (Φ y)) u := by
  funext r
  unfold hop
  rw [act_sum b Finset.univ (f := fun y s => φ y * act (bare g u y) (Φ y) s)
    (fun y _ => (measurable_act _ (hΦ y)).const_mul _)]
  exact Finset.sum_congr rfl fun y _ => by
    rw [act_scale _ (measurable_act _ (hΦ y)),act_comm _ _ (hΦ y)]

theorem act_walk (b : Kernel I) (l : List (I → ℝ≥0∞)) (hΦ : ∀ u, Measurable (Φ u)) (u : I) :
    act b (walk g l Φ u) = walk g l (fun y => act b (Φ y)) u := by
  induction l generalizing u with
  | nil => rfl
  | cons φ l ih =>
    rw [walk_cons,act_hop g b φ (measurable_walk g l hΦ),walk_cons]
    exact congrArg (fun Ψ => hop g φ Ψ u) (funext ih)

/-- Sum the reading over a window of starting sites. -/
def start (α : I → ℝ≥0∞) (Φ : I → Reading I) (q : I → ℝ) : ℝ≥0∞ := ∑ a, α a * Φ a q

theorem reverse (α : I → ℝ≥0∞) (l : List (I → ℝ≥0∞)) (f : I → ℝ≥0∞) (hF : Measurable F)
    (q : I → ℝ) :
    start α (walk g l (stop g f F)) q = start f (walk g l.reverse (stop g α F)) q := by
  induction l generalizing α F with
  | nil =>
    simp only [start,List.reverse_nil,walk_nil,stop,hop,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      rw [act_reverse g a b hF,mul_left_comm]
  | cons φ l ih =>
    have hS (h : I → ℝ≥0∞) (u : I) : Measurable (stop g h F u) := measurable_stop g h hF u
    have hl : start α (walk g (φ :: l) (stop g f F)) q =
        ∑ x, φ x * walk g l (stop g f (stop g α F x)) x q := by
      have hx (x a : I) : act (bare g a x) (walk g l (stop g f F) x) =
          walk g l (stop g f (act (bare g x a) F)) x := by
        rw [act_walk g _ l (hS f)]
        refine congrArg (fun Ψ => walk g l Ψ x) (funext fun y => ?_)
        rw [stop,act_hop g _ f (fun _ => hF),act_reverse g a x hF]
        rfl
      have hs (x : I) : walk g l (stop g f (stop g α F x)) x q =
          ∑ a, α a * walk g l (stop g f (act (bare g x a) F)) x q := by
        have he : stop g f (stop g α F x) = fun y s =>
            ∑ a, α a * stop g f (act (bare g x a) F) y s := by
          funext y s
          have h := congrFun (walk_sum g [f] Finset.univ
            (Φ := fun a _ s => α a * act (bare g x a) F s)
            (fun a _ => (measurable_act _ hF).const_mul _) y) s
          refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
          exact congrFun (hop_scale g f (Φ := fun _ => act (bare g x a) F)
            (fun _ => measurable_act _ hF) (α a) y) s
        rw [he,walk_sum g l Finset.univ (Φ := fun a y s => α a * stop g f (act (bare g x a) F) y s)
          (fun a y => (measurable_stop g f (measurable_act _ hF) y).const_mul _)]
        exact Finset.sum_congr rfl fun a _ => congrFun (walk_scale g l
          (measurable_stop g f (measurable_act _ hF)) (α a) x) q
      simp only [start,walk_cons,hop,hs,Finset.mul_sum,hx]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => mul_left_comm ..
    have hi (x : I) : φ x * walk g l (stop g f (stop g α F x)) x q =
        start f (walk g l.reverse (stop g (Pi.single x (φ x)) (stop g α F x))) q := by
      rw [← ih (Pi.single x (φ x)) (hS α x),start,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
        fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_mul],Pi.single_eq_same]
    rw [hl]
    simp only [hi,start]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum,List.reverse_cons,walk_append]
    refine congrArg (f b * ·) ?_
    have hw := congrFun (walk_sum g l.reverse Finset.univ
      (Φ := fun x => stop g (Pi.single x (φ x)) (stop g α F x))
      (fun x y => measurable_stop g _ (hS α x) y) b) q
    rw [← hw]
    refine congrArg (fun Ψ => walk g l.reverse Ψ b q) (funext fun y => funext fun s => ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [stop,hop,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_mul],Pi.single_eq_same]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

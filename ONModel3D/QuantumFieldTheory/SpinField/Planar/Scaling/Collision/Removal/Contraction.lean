module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge

/-! A marked sum over positions. At each position an insertion is
either the mark or a surviving leg, so it occurs linearly only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

variable {X Y : Type}

def mark (f : X → List X → ℝ) (l : List X) : ℝ :=
  ∑ j : Fin l.length, f (l.get j) (l.eraseIdx j.val)

theorem mark_cons (f : X → List X → ℝ) (a : X) (l : List X) :
    mark f (a :: l) = f a l + mark (fun b m => f b (a :: m)) l := by
  simp only [mark, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    List.eraseIdx_cons_zero, List.eraseIdx_cons_succ]
  rfl

theorem mark_map (f : Y → List Y → ℝ) (u : X → Y) (l : List X) :
    mark f (l.map u) = mark (fun b m => f (u b) (m.map u)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, mark_cons, mark_cons, ih]; rfl

theorem mark_combine {f g h : X → List X → ℝ} {a b : ℝ} (l : List X)
    (he : ∀ x m, f x m = a * g x m + b * h x m) :
    mark f l = a * mark g l + b * mark h l := by
  simp only [mark, he, Finset.sum_add_distrib, Finset.mul_sum]

theorem mark_insert {f : X → List X → ℝ} {x y z : X} {a b : ℝ}
    (hz : ∀ l, f z l = a * f x l + b * f y l)
    (hl : ∀ u s t, f u (s ++ z :: t) = a * f u (s ++ x :: t) + b * f u (s ++ y :: t))
    (s t : List X) :
    mark f (s ++ z :: t) =
      a * mark f (s ++ x :: t) + b * mark f (s ++ y :: t) := by
  induction s generalizing f with
  | nil =>
    simp only [List.nil_append, mark_cons]
    rw [hz, mark_combine (f := fun u l => f u (z :: l)) (a := a) (b := b) (g := fun u l => f u (x :: l))
      (h := fun u l => f u (y :: l)) t (fun u l => hl u [] l)]
    ring
  | cons u s ih =>
    simp only [List.cons_append, mark_cons]
    rw [hl, ih (f := fun v m => f v (u :: m)) (fun m => hz (u :: m))
      (fun v s t => hl v (u :: s) t)]
    ring

theorem mark_erase [DecidableEq X] (f : X → List X → ℝ)
    (hp : ∀ x l m, l.Perm m → f x l = f x m) (n : List X) :
    mark f n = (n.map fun x => f x (n.erase x)).sum := by
  conv_rhs =>
    arg 1
    rw [← List.ofFn_get n]
  rw [List.map_ofFn, List.sum_ofFn, List.ofFn_get]
  exact Finset.sum_congr rfl fun i _ => hp _ _ _ (List.erase_getElem i.isLt).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
end

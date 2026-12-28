module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Modulo

/-! Matrix products in the moving variables. In particular a right
inverse is allowed to be valid only eventually along the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {w : ι → ℝ}

def chain (p : Family ι E (G →L[ℝ] H)) (q : Family ι E (F →L[ℝ] G)) :
    Family ι E (F →L[ℝ] H) := product (ContinuousLinearMap.compL ℝ F G H) p q

def identity (ι E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Family ι E (F →L[ℝ] F) :=
  fun _ => constFormalMultilinearSeries ℝ E (ContinuousLinearMap.id ℝ F)

scoped infixr:80 " ⋄ " => chain

theorem chain_bounded {p : Family ι E (G →L[ℝ] H)} {q : Family ι E (F →L[ℝ] G)}
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) : BoundedCoeff l (p ⋄ q) :=
  bounded _ hp hq

theorem chain_assoc (p : Family ι E (G →L[ℝ] H)) (q : Family ι E (F →L[ℝ] G))
    (r : Family ι E (X →L[ℝ] F)) :
    Close l w ((p ⋄ q) ⋄ r) (p ⋄ q ⋄ r) :=
  assoc _ _ _ _ (fun _ _ _ => rfl) p q r

theorem chain_apply (p : Family ι E (G →L[ℝ] H)) (q : Family ι E (F →L[ℝ] G))
    (r : Family ι E F) : Close l w (apply (p ⋄ q) r) (apply p (apply q r)) :=
  assoc _ _ _ _ (fun _ _ _ => rfl) p q r

theorem Modulo.before {f : Family ι E X} {p q : Family ι E (G →L[ℝ] H)}
    {r : Family ι E (F →L[ℝ] G)} (hp : Modulo l w f p q) (hr : BoundedCoeff l r) :
    Modulo l w f (p ⋄ r) (q ⋄ r) :=
  hp.left _ hr

theorem Modulo.after {f : Family ι E X} {p q : Family ι E (G →L[ℝ] H)}
    {r : Family ι E (H →L[ℝ] F)} (hp : Modulo l w f p q) (hr : BoundedCoeff l r) :
    Modulo l w f (r ⋄ p) (r ⋄ q) :=
  hp.right _ hr

theorem Close.of_eventually {p q : Family ι E F}
    (he : ∀ᶠ s in l, ∀ n x, p s n (fun _ => x) = q s n (fun _ => x)) :
    Close l w p q := by
  intro n N
  have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter E)) l := tendsto_fst
  refine IsBigO.of_bound 0 ?_
  filter_upwards [ht.eventually he] with z hz
  rw [hz, sub_self, norm_zero, zero_mul]

/-- Exactly the constant identity on all diagonals, at late visits. -/
def IsIdentity (l : Filter ι) (p : Family ι E (F →L[ℝ] F)) : Prop :=
  ∀ᶠ s in l, ∀ n x, p s n (fun _ => x) = identity ι E F s n (fun _ => x)

theorem IsIdentity.before {p : Family ι E (F →L[ℝ] F)} (h : IsIdentity l p)
    (q : Family ι E (F →L[ℝ] G)) : Close l w (q ⋄ p) q := by
  refine Close.of_eventually ?_
  filter_upwards [h] with s hs n x
  rw [chain, diag, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n)),
    hs, Nat.sub_self, identity]
  · rfl
  intro i hi he
  have hi' := mem_range.mp hi
  rw [hs, identity, constFormalMultilinearSeries_apply_of_ne_zero (by omega : n - i ≠ 0),
    zero_apply, map_zero]

theorem IsIdentity.action {p : Family ι E (F →L[ℝ] F)} (h : IsIdentity l p)
    (q : Family ι E F) : Close l w (apply p q) q := by
  refine Close.of_eventually ?_
  filter_upwards [h] with s hs n x
  rw [apply, diag, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n)),
    hs, Nat.sub_zero, identity]
  · rfl
  intro i _ he
  rw [hs, identity, constFormalMultilinearSeries_apply_of_ne_zero he,
    zero_apply, map_zero, zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end

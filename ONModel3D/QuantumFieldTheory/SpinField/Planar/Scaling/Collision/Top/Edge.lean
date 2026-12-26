module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Polar.Definition

/-! The designated edge at the highest far charge, kelvin/top.md (4).
There are exactly d other partners, and each surviving word has the
same limiting coefficient b. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

open List (replicate)
open Removal (mark)

variable {I J : Type} {F : Stable.Data I} {d : ℕ} {b : ℝ} {l : I}

/-- The remaining d negative labels can be any fixed word. The constancy
hypothesis is used only for words with d positive labels in the given image. -/
theorem K_bound (hs : Stable.Symmetric F) (u : J → I) (x y : J) {n : List I}
    (hc : ∀ v : Fin d → J, F (List.ofFn (u ∘ v)) n = (b : ℂ))
    (he : Edge F (u y) l (replicate d (u x)) n) :
    |K F (l::n) (u x) (u y) d - b * (F [u y] [l]).re| ≤
      (d : ℝ) * b * (F [u x] [l]).re := by
  have hx : F (replicate d (u x)) n = (b : ℂ) := by
    simpa only [Function.comp_def,List.ofFn_const] using hc (fun _ => x)
  have hy (i : Fin (replicate d (u x)).length) :
      F (u y :: (replicate d (u x)).eraseIdx i.val) n = (b : ℂ) := by
    have hi : i.val < d := by simpa only [List.length_replicate] using i.isLt
    rw [List.eraseIdx_replicate,ite_eq_left hi]
    cases d with
    | zero => omega
    | succ k =>
      simpa only [Function.comp_def,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,
        List.ofFn_const,Nat.add_sub_cancel] using hc (Fin.cons y (fun _ => x))
  have hk : K F (l::n) (u x) (u y) d =
      (F (u y::replicate d (u x)) (l::n)).re := by
    rw [K,hs.perm List.perm_middle (List.Perm.refl _),List.append_nil]
  rw [hk,mul_comm b]
  rw [Edge,hx,Complex.ofReal_re,mark] at he
  simp only [hy,List.get_eq_getElem,List.getElem_replicate,Complex.ofReal_re,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,List.length_replicate,nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

/-- The same positive table as for three-label polarization suffices. -/
theorem K_bound_three (hs : Stable.Symmetric F) {x y z p : I}
    (hc : ∀ v : Fin d → Fin 3, F (List.ofFn (![x,y,z] ∘ v)) (replicate d p) = (b : ℂ))
    (he : Edge F y l (replicate d x) (replicate d p)) :
    |K F (l :: replicate d p) x y d - b * (F [y] [l]).re| ≤
      (d : ℝ) * b * (F [x] [l]).re :=
  K_bound hs ![x,y,z] 0 1 hc he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top

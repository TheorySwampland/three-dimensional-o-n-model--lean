module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
import Mathlib.Tactic

/-! Path densities under concatenation and reversal. The connecting
edge is retained explicitly when appending two paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

open Increment (density)

theorem density_rev (β : ℝ) (s : Path N L m) :
    density β m (fun i => s i.rev) = density β m s := by
  unfold density
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  dsimp only
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact P_symm _ _ _ _

theorem density_cast (β : ℝ) (h : m = n) (s : Path N L n) :
    density β m (s ∘ Fin.cast (congrArg Nat.succ h)) = density β n s := by
  subst m
  rfl

theorem density_cons (β : ℝ) (x : Layer N L) (s : Path N L m) :
    density β (m+1) (Fin.cons x s) = P N L β 1 x (s 0) * density β m s := by
  unfold density
  rw [Fin.prod_univ_succ]
  congr 1

theorem density_append (β : ℝ) (s : Path N L m) (t : Path N L n) :
    density β (m+1+n) (Fin.append (m := m+1) (n := n+1) s t) =
      density β m s * P N L β 1 (s (Fin.last m)) (t 0) * density β n t := by
  unfold density
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      change P N L β 1 (Fin.append s t (i.castSucc.castAdd (n+1)))
        (Fin.append s t (i.succ.castAdd (n+1))) = _
      rw [Fin.append_left, Fin.append_left]
    change P N L β 1 (Fin.append s t ((Fin.last m).castAdd (n+1)))
      (Fin.append s t (Fin.natAdd (m+1) (0 : Fin (n+1)))) = _
    rw [Fin.append_left, Fin.append_right]
  refine Finset.prod_congr rfl fun i _ => ?_
  change P N L β 1 (Fin.append s t (Fin.natAdd (m+1) i.castSucc))
    (Fin.append s t (Fin.natAdd (m+1) i.succ)) = _
  rw [Fin.append_right, Fin.append_right]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end

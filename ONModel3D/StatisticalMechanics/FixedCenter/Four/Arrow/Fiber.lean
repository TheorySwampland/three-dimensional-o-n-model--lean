module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Pair

/-! A fixed merged edge table admits only finitely many decompositions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

omit [Fintype E] in
theorem le_total (m : Flow E) (a : E × Bool) : m a ≤ total m a.1 := by
  rcases a with ⟨e, rfl | rfl⟩ <;> simp [total, XY.Current.count]

omit [Fintype E] in
theorem le_merge (z : Pair E) (a : E × Bool) :
    z.1 a ≤ merge z a.1 ∧ z.2 a ≤ merge z a.1 :=
  ⟨(le_total z.1 a).trans (Nat.le_add_right _ _), (le_total z.2 a).trans (Nat.le_add_left _ _)⟩

instance finiteFiber (n : E → ℕ) : Finite (Fiber n) := by
  let f (z : Fiber n) : ∀ a : E × Bool, Fin (n a.1 + 1) × Fin (n a.1 + 1) :=
    fun a => ⟨⟨z.val.1 a, Nat.lt_succ_of_le ((le_merge z.val a).1.trans_eq (congrFun z.property _))⟩,
      ⟨z.val.2 a, Nat.lt_succ_of_le ((le_merge z.val a).2.trans_eq (congrFun z.property _))⟩⟩
  refine Finite.of_injective f fun x y h => Subtype.ext (Prod.ext (funext fun a => ?_)
    (funext fun a => ?_))
  · exact congrArg (fun t => t.1.val) (congrFun h a)
  · exact congrArg (fun t => t.2.val) (congrFun h a)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end

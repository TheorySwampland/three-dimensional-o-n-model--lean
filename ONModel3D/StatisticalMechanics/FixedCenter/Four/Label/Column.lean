module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Result
import Mathlib.Tactic

/-! A column replacement in the output comes from the old draw on retained
edges, and from the new draw on marked edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}

def setColumn (ω : World N V E m) (i : Index E) (w : Clip.Column m) : World N V E m :=
  (ω.1,Clip.splice ω.2 i w)

def setValue (ω : World N V E m) (i : Index E) (k : ℕ) (x : Mesh.State Unit) : Snapshot N V E :=
  (ω.1, Function.update (Mesh.X ω.2 k) i (x ()))

theorem now_setColumn (ω : World N V E m) (i : Index E) (w : Clip.Column m) (k : ℕ) :
    now (setColumn ω i w) k = setValue ω i k (Mesh.X w k) := by
  simp only [now,setColumn,setValue,Clip.X_splice]

theorem measurable_setValue (ω : World N V E m) (i : Index E) (k : ℕ) :
    Measurable (setValue ω i k) := by
  refine measurable_const.prodMk (Measurable.of_eval fun l => ?_)
  by_cases hl : l = i
  · subst l
    simp only [Function.update_self]
    exact measurable_pi_apply _
  simp only [Function.update_of_ne hl]
  exact measurable_const

theorem measurable_setColumn [Fintype E] (ω : World N V E m) (i : Index E) :
    Measurable (setColumn ω i) :=
  measurable_const.prodMk ((Clip.continuous_splice i).measurable.comp
    (measurable_const.prodMk measurable_id))

theorem column_other (ω : World N V E m) (w : Clip.Column m)
    {l : Index E} (hl : l ≠ i) :
    Clip.column (setColumn ω i w).2 l = Clip.column ω.2 l := by
  simp only [setColumn,Clip.column_splice,Function.update_of_ne hl]

theorem good_setColumn {w w' : Clip.Column m} (h : Good C R (setColumn ω i w))
    (hw' : Mesh.maximum w' () ≤ R) : Good C R (setColumn ω i w') := by
  refine ⟨h.1,fun l => ?_⟩
  by_cases hl : l = i
  · subst l
    simpa only [setColumn,Clip.maximum_splice] using hw'
  simpa only [setColumn,Clip.maximum_splice_other _ hl] using h.2 l

variable [DecidableEq V]

theorem replace_old (G : Graph N V E) (x y : World N V E m) (hi : i.1.1.1 ∉ I)
    (w : Clip.Column m) :
    Fill.replaceWorld G I (setColumn x i w) y = setColumn (Fill.replaceWorld G I x y) i w := by
  refine Prod.ext rfl ?_
  funext k l
  by_cases hl : l = i
  · subst l
    simp [setColumn,Fill.replaceWorld,Clip.splice,hi]
  by_cases he : l.1.1.1 ∈ I <;> simp [setColumn,Fill.replaceWorld,Clip.splice,hl,he]

theorem replace_new (G : Graph N V E) (x y : World N V E m) (hi : i.1.1.1 ∈ I)
    (w : Clip.Column m) :
    Fill.replaceWorld G I x (setColumn y i w) = setColumn (Fill.replaceWorld G I x y) i w := by
  refine Prod.ext rfl ?_
  funext k l
  by_cases hl : l = i
  · subst l
    simp [setColumn,Fill.replaceWorld,Clip.splice,hi]
  by_cases he : l.1.1.1 ∈ I <;> simp [setColumn,Fill.replaceWorld,Clip.splice,hl,he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end

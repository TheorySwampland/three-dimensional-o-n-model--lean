module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Shared
import Mathlib.Tactic.Ring

/-! Flatten the double sum of fine contributions. Paired records
coincide from the outermost redrawn cell onward, so enlarging
the summation box further does not affect the increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable {a' : ℕ} [Fintype Ω] [Fintype Θ] [Nonempty U] {J : Joint Ω Θ U V R' R}
    {F : ∀ k, Word U k → ℝ}

theorem block_sum (J : Joint Ω Θ U V R' R) (m k L' : ℕ) (F : ∀ k, Word U k → ℝ) (x : Ω) :
    ∑ i ∈ box k, Tape.block J m F L' i x =
      windowField F (3*L') (combine k m) (J.X x) := by
  unfold Tape.block windowField
  rw [← sum_coe_sort (box k),← sum_coe_sort (box (combine k m))]
  simp only [← sum_coe_sort (box m)]
  rw [← Fintype.sum_prod_type (fun z : ↥(box k) × ↥(box m) =>
    partialField F (3*L') (Reference.shift (Tape.point m z.1.val z.2.val) (Carrier.extend (J.X x))))]
  exact Fintype.sum_equiv (Tree.grid k m) _ _ (fun _ => rfl)

omit [Fintype Ω] [Fintype Θ] in
private theorem enlarge {u v : Word U (8*R')} {b c d : ℕ} (h : c ≤ d) (hp : b+3*L' ≤ c)
    (he : ∀ j ∉ box b, Carrier.extend u j = Carrier.extend v j) :
    windowField F (3*L') c u - windowField F (3*L') c v =
      windowField F (3*L') d u - windowField F (3*L') d v := by
  rw [windowField,windowField,windowField,windowField,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_subset (box_subset h) ?_
  intro j _ hj
  refine sub_eq_zero.mpr (sum_congr rfl fun k hk => congrArg (F k) ?_)
  funext y
  refine he (j+y.val) ?_
  intro ht
  have hy := shift_window j y.property
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  exact hj (reach (reverse_window hy) ht (by omega))

variable [MeasurableSpace U] [MeasurableSpace V] [Nonempty V] {u : Letters U} {v : Letters V}
    {κ D : ℝ}

namespace Schedule

variable (h : Schedule W p l t H f r) (hw : W.Presents J u v F p l L' L κ D)
    (g : Fits m l H d L' L a' a R' R) (hz : Coupled r W x z)

include h hw hz

theorem fine_outer (j : Site) (hj : j ∉ box (combine (3*R) m)) :
    Carrier.extend (J.X x) j = Carrier.extend (J.X z) j :=
  hw.outer hz.extra (h.shared_cell hw.complete hz) hj

include g

theorem outer (j : Site) (hj : j ∉ box (2*R')) :
    Carrier.extend (J.X x) j = Carrier.extend (J.X z) j :=
  h.fine_outer hw hz j (fun he => hj (box_subset g.outer he))

theorem increment :
    ∑ i ∈ box (3*R+2*L), (Tape.block J m F L' i x - Tape.block J m F L' i z) =
      windowField F (3*L') (3*R'+2*L') (J.X x) -
      windowField F (3*L') (3*R'+2*L') (J.X z) := by
  rw [sum_sub_distrib,block_sum,block_sum]
  exact enlarge g.nested g.pad (h.fine_outer hw hz)

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Late
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All later cells are paid from a single reserve of the layer where they arrive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

variable {X : Type} {R : Register X} {m n j L k : ℕ} {B c u : ℝ} {x z : ℂ}

theorem Layers.paid (h : Layers m n L B c u j R x z)
    (hc : c ≤ log 2 / 4) (hu : 0 ≤ u)
    (ht : sumRate L u j n ≤ 1) (hk : R.count n j ≤ k) :
    Paid B (exp (c*m)) k (sumRate L u j n) x z := by
  induction h generalizing k with
  | done hx hz =>
    simp only [sumRate,Ico_self,sum_empty]
    exact .terminal hx hz
  | @step j R G I S U Y w d f g hj hL hm hy hb _ ih =>
    have he : sumRate L u j n = L*(u*(1/2)^j) + sumRate L u (j+1) n :=
      sum_eq_sum_Ico_succ_bot hj _
    rw [he] at ht ⊢
    have hr : 0 ≤ (L:ℝ)*(u*(1/2)^j) := by positivity
    have ht' := (le_add_of_nonneg_left hr).trans ht
    have hl : (L:ℝ)*(u*(1/2)^j) ≤ 1 :=
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans ht
    have ha := G.anchored (S := S) (U := U) (m := d)
      R hj hL (by positivity : 0 ≤ u*(1/2)^j) hl hm (charge (m := m) hc hb)
    have ha' : Anchored S (G.hits S U (R.current j)) (G.neighbors S U)
        (stamp (keep S m j) (exp (c*m)) w) d (u*(1/2)^j) (L*(u*(1/2)^j)*k) :=
      { ha with initial := ha.initial.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hr) }
    refine .next (g := g) ha' ht' (collect G S U (R.current j) w f) rfl ?_
    intro V hV hA
    have hv := mem_powerset.mp hV
    refine ih V hv hA ht' ?_
    refine ((Joining.Precision.Partition.next R j (V.biUnion Y)).next n j hj).trans (Nat.add_le_add ?_
      (added_next R j hy V hv))
    rwa [count_next]

theorem Layers.start (h : Layers m n L B c u 0 R x z) (hc : c ≤ log 2 / 4)
    (hu : 0 ≤ u) (hl : 2*L*u ≤ 1) (hk : ∑ j ∈ range n, (R.stops j).card ≤ k) :
    Paid B (exp (c*m)) k (sumRate L u 0 n) x z :=
  h.paid hc hu ((sumRate_le hu L n).trans hl) (by rwa [Register.first])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end

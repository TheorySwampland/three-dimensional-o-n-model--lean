module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Point

/-! Read the shell coefficients and their convergent translates with the smaller address rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

open Transfer.Shell (adjust)

variable {E : ℝ → Transfer.Shell.Operator} {s : NNReal}
    (e : Transfer.Shell.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Transfer.Shell.Law F u r η (E x))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

def shell (v : ℝ) (e : Transfer.Shell.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Transfer.Shell.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (X : Finset Site) : Bare F u r X η θ K :=
  Slice.bare hw hK fun a j =>
    point v (Transfer.Shell.point (Transfer.Shell.law_coeff e hs h j) (e.bound j) a X)

theorem shell_eval (v : ℝ) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((shell v e hs h hw hK X).run a j w) f =
      ∑ m ∈ range w.val.1, if IsPoint w.val m then
        e.z j (Transfer.Shell.test f (atPoint v m w)) (adjust η a,m,w.val) else 0 := by
  let P := Transfer.Shell.point (Transfer.Shell.law_coeff e hs h j) (e.bound j) a X
  refine (point_eval v P w f).trans (sum_congr rfl fun m _ => ?_)
  rw [Contact.PointRow.step]
  split
  · change N.eval _ (Transfer.Shell.register (Transfer.Shell.law_coeff e hs h j)
      (adjust η a) m w) _ = _
    rw [Transfer.Shell.register_eval,fixed_test]
  rw [map_zero,_root_.zero_apply]

theorem shell_translate (v : ℝ) (z : ℝ) (hz : ‖z‖ < (s:ℝ))
    (ha : η.val ≤ a.val) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun j => z^j * N.eval _ ((shell v e hs h hw hK X).run a j w) f)
      (∑ m ∈ range w.val.1, if IsPoint w.val m then
        E (t+z) (Transfer.Shell.test f (atPoint v m w)) (a,m,w.val) else 0) := by
  have hh (m : ℕ) : HasSum (fun n => z^n *
      (if IsPoint w.val m then e.z n (Transfer.Shell.test f (atPoint v m w)) (a,m,w.val) else 0))
      (if IsPoint w.val m then E (t+z) (Transfer.Shell.test f (atPoint v m w)) (a,m,w.val) else 0) := by
    by_cases hm : IsPoint w.val m
    · simp only [ite_eq_left hm]
      let L := (ContinuousLinearMap.apply ℝ ℝ (Transfer.Shell.test f (atPoint v m w))).comp
        (Transfer.atRow (a,m,w.val))
      exact ((e.sum z hz).mapL L).congr_fun fun n => by rw [map_smul]; rfl
    simp only [ite_eq_right hm,mul_zero]
    exact hasSum_zero
  refine (hasSum_sum (s := range w.val.1) fun m _ => hh m).congr_fun fun n => ?_
  rw [shell_eval,adjust,ite_eq_left ha,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end

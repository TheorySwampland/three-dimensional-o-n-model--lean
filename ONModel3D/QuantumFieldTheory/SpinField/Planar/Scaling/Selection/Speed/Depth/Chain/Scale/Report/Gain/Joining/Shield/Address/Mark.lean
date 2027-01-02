module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Point

/-! A seam term uses the same address as the chain carrying that mark. Each level remains a separate summand. -/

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

open Room (markSet)
open Transfer.Shell (adjust)
variable {L : Seam.Operator}

def markSum (v : ℝ) (h : Seam.Law F u r η L) (a : Wide) (w : Fiber F u r X) :=
  ∑ m ∈ markSet w.val, send (atMark v m w) (Seam.register h a m w)

theorem mark_eval (v : ℝ) (h : Seam.Law F u r η L) (a : Wide)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (markSum v h a w) f =
    ∑ m ∈ markSet w.val, L (Transfer.Shell.test f (atMark v m w)) (a,m,w.val) := by
  simp only [markSum,map_sum,_root_.sum_apply,send_eval,Seam.register_eval,fixed_test]

def marked (v : ℝ) (h : Seam.Law F u r η L) (hL : ‖L‖ ≤ K) (a : Wide) (X : Finset Site) :
    Slice F u r X K where
  run := markSum v h (adjust η a)
  test f := by
    simp only [markSum,map_sum,_root_.sum_apply]
    exact Seam.measurable_sum fun m =>
      send_test (Seam.register_meas h _ m) (mark_meas v m) f
  nonneg := (norm_nonneg _).trans hL
  bound w := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => K) fun m _ =>
      (send_bound _ _).trans ((Seam.register_bound h _ m w).trans hL)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Seam.budget ..) ((norm_nonneg _).trans hL)

variable {E : ℝ → Seam.Operator} {s : NNReal}
    (e : Seam.Expansion E K s t) (hs : 0 < s) (h : ∀ x, Seam.Law F u r η (E x))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

def seam (v : ℝ) (e : Seam.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Seam.Law F u r η (E x)) (hw : η.val < θ.val) (hK : 1 ≤ K)
    (X : Finset Site) : Bare F u r X η θ K :=
  Slice.bare hw hK fun a j => marked v (Seam.law_coeff e hs h j) (e.bound j) a X

theorem seam_eval (v : ℝ) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((seam v e hs h hw hK X).run a j w) f =
      ∑ m ∈ markSet w.val, e.z j (Transfer.Shell.test f (atMark v m w)) (adjust η a,m,w.val) :=
  mark_eval v _ _ w f

theorem seam_translate (v : ℝ) (z : ℝ) (hz : ‖z‖ < (s:ℝ))
    (ha : η.val ≤ a.val) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun j => z^j * N.eval _ ((seam v e hs h hw hK X).run a j w) f)
      (∑ m ∈ markSet w.val, E (t+z) (Transfer.Shell.test f (atMark v m w)) (a,m,w.val)) := by
  have hh (m : ℕ) : HasSum (fun n => z^n * e.z n (Transfer.Shell.test f (atMark v m w)) (a,m,w.val))
      (E (t+z) (Transfer.Shell.test f (atMark v m w)) (a,m,w.val)) := by
    let L := (ContinuousLinearMap.apply ℝ ℝ (Transfer.Shell.test f (atMark v m w))).comp
      (Transfer.atRow (a,m,w.val))
    exact ((e.sum z hz).mapL L).congr_fun fun n => by rw [map_smul]; rfl
  refine (hasSum_sum (s := markSet w.val) fun m _ => hh m).congr_fun fun n => ?_
  rw [seam_eval,adjust,ite_eq_left ha,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Dispatch

/-! Resolve every point operation by its old leg. A graph with no points contributes the zero measure. -/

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

open Contact (PointRow)

theorem fixed_test (f : Table.Map (Site × Fiber F u r X)) (x y : Site) :
    Transfer.Shell.test (fixed x f) y = Transfer.Shell.test f x := by
  apply Table.ext
  intro w
  simp only [Transfer.Shell.test,N.pre_apply,fixed_apply,Transfer.Shell.target]

def pointSum (v : ℝ) (p : PointRow F u r X B) (w : Fiber F u r X) :=
  ∑ m ∈ range w.val.1, send (atPoint v m w) (p.step m w)

theorem point_eval (v : ℝ) (p : PointRow F u r X B) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (pointSum v p w) f =
    ∑ m ∈ range w.val.1, N.eval _ (p.step m w) (fixed (atPoint v m w) f) := by
  simp only [pointSum,map_sum,_root_.sum_apply,send_eval]

def point (v : ℝ) (p : PointRow F u r X B) : Slice F u r X B where
  run := pointSum v p
  test f := by
    have ht (n : ℕ) : Measurable fun w : Fiber F u r X =>
        ∑ m ∈ range n, N.eval _ (send (atPoint v m w) (p.step m w)) f :=
      Finset.measurable_fun_sum _ fun m _ => send_test (p.step_test m) (point_meas v m) f
    have h : Measurable fun t : Fiber F u r X × ℕ =>
        ∑ m ∈ range t.2, N.eval _ (send (atPoint v m t.1) (p.step m t.1)) f :=
      measurable_from_prod_countable_left ht
    have hm : Measurable fun w : Fiber F u r X => w.val.1 :=
      measurable_length.comp measurable_subtypeVal
    simpa only [pointSum,map_sum,_root_.sum_apply,Function.comp_def,id_eq] using!
      h.comp (measurable_id.prodMk hm)
  nonneg := p.nonneg
  bound w := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => B) fun m _ => ?_).trans ?_)
    · refine (send_bound _ _).trans ?_
      rw [PointRow.step]
      split
      · exact p.bound m w ‹_›
      rw [norm_zero]
      exact p.nonneg
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Contact.length_le ..) p.nonneg

theorem point_fixed (v : ℝ) (p : PointRow F u r X B) (w : Fiber F u r X)
    (f g : Table.Map (Site × Fiber F u r X))
    (h : ∀ m, IsPoint w.val m → ∀ y, f (atPoint v m w,y) = g (Transfer.Shell.mark m w,y))
    (hp : ∀ m, IsPoint w.val m →
      N.eval _ (p.run m w) g = N.eval _ (p.run m w) (fixed (Transfer.Shell.mark m w) g)) :
    N.eval _ ((point v p).run w) f = N.eval _ (p.row.run w) g := by
  refine (point_eval v p w f).trans ((sum_congr rfl fun m _ => ?_).trans (p.eval_all w g).symm)
  rw [PointRow.step]
  split
  · rename_i hm
    rw [hp m hm]
    exact congrArg (N.eval _ _) (Table.ext fun t => by rw [fixed_apply,fixed_apply,h m hm])
  rw [map_zero,_root_.zero_apply,_root_.zero_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end

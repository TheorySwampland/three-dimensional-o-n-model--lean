module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Label

/-! A retained operation on a token has exactly the same marked and unmarked effects as the quiet operation. -/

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

theorem retain_shell {E : ℝ → Transfer.Shell.Operator} {s : NNReal}
    (v : ℝ) (e : Transfer.Shell.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Transfer.Shell.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (X : Finset Site) :
    Retags v (shell v e hs h hw hK X) (Transfer.Shell.bare e hs h hw hK X) := by
  intro a j w f g he
  let P := Transfer.Shell.point (Transfer.Shell.law_coeff e hs h j) (e.bound j) a X
  refine point_fixed v P w f g (fun m hm y => he _ (point_mem hm) _ _) ?_
  intro m _
  simp only [P,Transfer.Shell.point,Transfer.Shell.register_eval,fixed_test]

theorem retain_seam {E : ℝ → Seam.Operator} {s : NNReal}
    (v : ℝ) (e : Seam.Expansion E K s t) (hs : 0 < s)
    (h : ∀ x, Seam.Law F u r η (E x)) (hw : η.val < θ.val)
    (hK : 1 ≤ K) (X : Finset Site) :
    Retags v (seam v e hs h hw hK X) (Seam.bare e hs h hw hK X) := by
  intro a j w f g he
  rw [seam_eval]
  change _ = N.eval _ (Seam.total (Seam.law_coeff e hs h j) (adjust η a) w) g
  rw [Seam.total_eval]
  refine sum_congr rfl fun m hm => ?_
  rw [Seam.register_eval]
  have ht : Transfer.Shell.test f (atMark v m w) = Transfer.Shell.test g (Seam.mark m w) := by
    apply Table.ext
    intro z
    simp only [Transfer.Shell.test,N.pre_apply,Transfer.Shell.target,atMark]
    exact he _ (mark_mem (Room.mem_markSet.mp hm)) _ _
  rw [ht]

variable {P Q : Bare F u r V η θ B}

theorem Retags.forget (hp : Retags v P Q) (a : Wide) (j : ℕ)
    (w : Fiber F u r V) (f : Table.Map (Fiber F u r V)) :
    N.eval _ (P.run a j w) (N.pre Prod.snd measurable_snd f) =
    N.eval _ (Q.run a j w) (N.pre Prod.snd measurable_snd f) :=
  hp a j w _ _ fun _ _ _ _ => rfl

theorem Retags.visit (hp : Retags v P Q) (hf : Fit F) (hr : 0 < r) (h : u + v ≤ r)
    (a : Wide) (j : ℕ) (w : Mark F u r V) (hx : w.1 ⊆ V)
    (hw : Carrier F u r w.1 w.2.val) :
    P.visit a j w = Q.quiet.visit a j w := by
  rw [Bare.quiet_visit]
  apply N.ext
  intro f
  rw [Bare.visit,N.eval_reindex,N.eval_reindex]
  refine hp _ _ _ _ _ fun i hi z y => ?_
  rw [N.pre_apply,N.pre_apply,Bare.track,Bare.keep]
  rcases active hf hr h hx hw hi with ⟨hv,hy,_⟩ | ⟨hv,_⟩
  · rw [ite_eq_left hv,insert_eq_of_mem hy]
  rw [ite_eq_right hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end

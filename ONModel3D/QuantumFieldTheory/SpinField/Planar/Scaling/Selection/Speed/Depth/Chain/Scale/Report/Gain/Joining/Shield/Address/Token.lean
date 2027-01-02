module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Program

/-! On a valid token every recorded nonbulk site already belongs to the tag. The unmarked insertion is literally the same as in the stopped calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem visit_add {B C : ℝ} (P : Bare F u r X a₀ θ B) (Q : Bare F u r X a₀ θ C)
    (a : Wide) (j : ℕ) (w : Mark F u r X) :
    (P.add Q).visit a j w = P.visit a j w + Q.visit a j w := by
  simp only [Bare.visit,Bare.add,map_add]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem Retags.zero {B : ℝ} {P Q : Bare F u r X a₀ θ B}
    (hp : Retags 0 P Q) (hf : Fit F) (a : Wide) (j : ℕ) (w : Mark F u r X) :
    P.visit a j w = Q.quiet.visit a j w := by
  rw [Bare.quiet_visit]
  apply N.ext
  intro f
  rw [Bare.visit,N.eval_reindex,N.eval_reindex]
  refine hp _ _ _ _ _ fun i _ z y => ?_
  have hn : ¬ fits F 0 r (Contact.cell F u r X i) i :=
    not_lt.mpr (add_nonneg (norm_nonneg _)
      (mul_nonneg (Room.of_fit hf).pos.le (i.last_pos F.ratio_ge).le))
  rw [N.pre_apply,N.pre_apply,Bare.track,Bare.keep]
  simp only [report,ite_eq_right hn,ite_eq_right (skipped_out X)]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem visit_agree {B C D : ℝ} {P P₁ : Bare F u r X a₀ θ B} {Q Q₁ : Bare F u r X a₀ θ C}
    (R : Bare F u r X a₀ θ D) (a : Wide) (j : ℕ) (w : Mark F u r X)
    (hP : P.visit a j w = P₁.visit a j w) (hQ : Q.visit a j w = Q₁.visit a j w) :
    ((P.add R).add Q).visit a j w = ((P₁.add R).add Q₁).visit a j w := by
  rw [visit_add,visit_add,visit_add,visit_add,hP,hQ]

theorem visit_zero (hD : MeasurableSet D) (a : Wide) (j : ℕ) (w : Mark G u r X) :
    (E A h hs hb hw 0 hD X).visit a j w = (settled A h hs hb hw hD X).visit a j w := by
  exact visit_agree (volumeRow A h hs hb hw hD X) a j w
    ((legs_retag A h hs hw 0 X).zero hs.fit a j w)
    ((seam_retag A hw 0 X).zero hs.fit a j w)

theorem token_visit {δ : ℝ} (hδ : u+δ ≤ r) (hD : MeasurableSet D)
    (a : Wide) (j : ℕ) (w : Token G u r X) :
    (E A h hs hb hw δ hD X).visit a j (Precision.Seed.mark w) =
      (settled A h hs hb hw hD X).visit a j (Precision.Seed.mark w) := by
  exact visit_agree (volumeRow A h hs hb hw hD X) a j (Precision.Seed.mark w)
    ((legs_retag A h hs hw δ X).visit hs.fit hb.spacing hδ a j
      (Precision.Seed.mark w) w.property.1 w.property.2)
    ((seam_retag A hw δ X).visit hs.fit hb.spacing hδ a j
      (Precision.Seed.mark w) w.property.1 w.property.2)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
private theorem insertion_eq {B : ℝ} {P Q : Insertion F u r X a₀ θ B}
    (he : P.run = Q.run) : P = Q := by
  cases P
  cases Q
  dsimp only at he
  subst_vars
  rfl

theorem unmarked {δ : ℝ} (hδ : u+δ ≤ r) (hD : MeasurableSet D) (X : Finset Site) :
    (E A h hs hb hw δ hD X).unmarked = (settled A h hs hb hw hD X).unmarked := by
  apply insertion_eq
  funext a j w
  simp only [Bare.unmarked,token_visit A h hs hb hw hδ hD a j w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end

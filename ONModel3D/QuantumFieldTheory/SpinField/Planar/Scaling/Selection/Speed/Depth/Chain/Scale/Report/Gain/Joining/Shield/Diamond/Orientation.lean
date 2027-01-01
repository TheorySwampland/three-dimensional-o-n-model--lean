module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Choice

/-! Two simultaneously obstructing chains face one another. In a nested pair the new center is between the two spheres. In an apart pair it lies outside both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}

def Gate.enters (g : Gate F q) : Prop := radius (q.1-g.ball.1) < g.ball.2.val

def Gate.keeps (g : Gate F q) (x : Item) : Prop :=
  x ≠ g.item ∧ (Within F.protect F.ratio.val x g.item ↔ g.enters)

def Gate.setsAside (g : Gate F q) (x : Item) : Prop :=
  x ≠ g.item ∧ ¬ (Within F.protect F.ratio.val x g.item ↔ g.enters)

structure Adjacent (g h : Gate F q) : Prop where
  fit : Fit F
  free : Free F.protect F.ratio.val g.item h.item
  left : 8 * q.2.val ≤ g.ball.2.val
  right : 8 * q.2.val ≤ h.ball.2.val

theorem adjacent (hf : Fit F) (hw : Buffered F.protect F.ratio.val q w)
    (hg : g.item ∈ nodes w) (hh : h.item ∈ nodes w) (he : g ≠ h) : Adjacent g h := by
  obtain ⟨a,ha,ea⟩ := Gate.cut hf hw.legal hg
  obtain ⟨b,hb,eb⟩ := Gate.cut hf hw.legal hh
  refine ⟨hf,?_,hw.gate ha g.meets,hw.gate hb h.meets⟩
  rw [← ea,← eb]
  exact hw.legal (fun e => he (Gate.eq (ea.symm.trans ((congrArg w.2 e).trans eb))))

namespace Adjacent

variable (p : Adjacent g h)
include p

theorem swap : Adjacent h g := ⟨p.fit,p.free.symm,p.right,p.left⟩

theorem distinct : g.item ≠ h.item := by
  intro e
  have hp := p.free
  rw [e] at hp
  exact Network.Flow.Mark.Tree.free_irrefl p.fit.one F.ratio_ge _ hp

theorem within (he : Within F.protect F.ratio.val g.item h.item) : h.enters := by
  have hF := of_fit p.fit
  obtain ⟨gi,_,gl,_⟩ := g.mark.bounds hF
  obtain ⟨hi,_,_,hh⟩ := h.mark.bounds hF
  have hh' : h.ball.2.val / F.protect ≤ h.ball.2.val / 4 :=
    div_le_div_of_nonneg_left h.ball.2.property.le (by norm_num) hF.protect
  rw [Within,gi,hi] at he
  unfold Gate.enters
  have hp : 0 < h.ball.2.val := h.ball.2.property
  linarith only [he,hh,hh',p.right,hp,triangle q.1 g.ball.1 h.ball.1,
    g.meets.2,mul_le_mul_of_nonneg_left gl hF.pos.le]

theorem exterior (he : Within F.protect F.ratio.val g.item h.item) : ¬g.enters := by
  have hF := of_fit p.fit
  obtain ⟨gi,_,gl,_⟩ := g.mark.bounds hF
  have hi := (h.mark.bounds hF).1
  have hh := (h.mark.edge_le hF).trans h.meets.1
  rw [Within,gi,hi] at he
  unfold Gate.enters
  have hp : 0 < g.ball.2.val := g.ball.2.property
  linarith only [he,hh,p.left,hp,triangle q.1 g.ball.1 h.ball.1,
    mul_le_mul_of_nonneg_left gl hF.pos.le,
    mul_le_mul_of_nonneg_right hF.protect g.ball.2.property.le]

theorem separated (he : Apart F.protect F.ratio.val g.item h.item) : ¬h.enters := by
  have hF := of_fit p.fit
  obtain ⟨gi,_,gl,_⟩ := g.mark.bounds hF
  obtain ⟨hi,_,hl,_⟩ := h.mark.bounds hF
  rw [Apart,gi,hi] at he
  unfold Gate.enters
  have hp : 0 < h.ball.2.val := h.ball.2.property
  linarith only [he,g.meets.2,p.right,hp,triangle g.ball.1 q.1 h.ball.1,
    radius_flip g.ball.1 q.1,mul_le_mul_of_nonneg_left gl hF.pos.le,
    mul_le_mul_of_nonneg_left hl hF.pos.le,
    mul_le_mul_of_nonneg_right hF.protect h.ball.2.property.le]

theorem orientation : Within F.protect F.ratio.val g.item h.item ↔ h.enters := by
  refine ⟨p.within,fun he => ?_⟩
  rcases p.free with ha|ha|ha
  · exact False.elim (p.separated ha he)
  · exact ha
  exact False.elim (p.swap.exterior ha he)

theorem keeps : h.keeps g.item := ⟨p.distinct,p.orientation⟩

theorem outer (he : g.enters) : ¬h.enters := p.swap.exterior (p.swap.orientation.mpr he)

end Adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end

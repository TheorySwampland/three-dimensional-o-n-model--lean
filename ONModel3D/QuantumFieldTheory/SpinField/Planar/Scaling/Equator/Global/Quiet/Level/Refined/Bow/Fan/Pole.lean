module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Bisector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Single
import Mathlib.Tactic.Linarith

/-! Supply the support predicates for the central disk and the
join or intersection of the endpoint disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric
open Latitude (widths)

variable {θ d t b r h : ℝ} {k : ℝ → ℝ} {X : ℝ → Set ℂ}

namespace Scene

theorem half_turn (e : Scene θ d (2*t) h) : t ∈ Ioc 0 (π/2) :=
  ⟨by linarith only [e.angle.1],by linarith only [e.angle.2]⟩

theorem inside (e : Scene θ d (2*t) h) (b : ℝ) :
    b-2*t ∈ band b (2*t) ∧ b ∈ band b (2*t) ∧ b+2*t ∈ band b (2*t) :=
  ⟨⟨le_rfl,by linarith only [e.angle.1]⟩,⟨sub_le_self _ e.angle.1.le,
    le_add_of_nonneg_right e.angle.1.le⟩,⟨by linarith only [e.angle.1],le_rfl⟩⟩

theorem draw (e : Scene θ d (2*t) h) {f : (ℝ → Prop) → Prop}
    (hx : Sheet X) (hf : Test (band b (2*t)) f)
    (he : ∀ r ∈ widths, ∀ x, x ∈ X r ↔ f (fun v => x ∈ cap (θ,r) d v))
    (hs : ∀ r ∈ widths, MeetsAt θ d r f ((notch θ d b t k).start r) ∧
      MeetsAt θ d r f ((notch θ d b t k).finish r)) :
    Drawn θ d h (notch θ d b t k) X := by
  refine ⟨hx,band b (2*t),f,hf,he,fun r hr => ⟨?_,hs r hr⟩⟩
  intro v hv
  have hh := e.view hr
  have ht : |v-b| ≤ 2*t :=
    abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  refine (post_dist hh v b).trans ?_
  linarith only [mul_le_mul hh.gap.2 ht (abs_nonneg _) hh.turn.1.le,e.span,e.positive]

theorem central (e : Scene θ d (2*t) h) (hk : Crossing θ d t k) (b : ℝ) :
    Drawn θ d h (notch θ d b t k) (fun r => cap (θ,r) d b) := by
  refine e.draw (f := fun P => P b) (single e.base e.turn b) ?_ (fun _ _ _ => Iff.rfl) ?_
  · intro P Q hp
    exact hp b (e.inside b).2.1
  intro r hr
  have ha := (hk.meet_start (e.view hr) b).1
  have hb := (hk.meet_finish (e.view hr) b).1
  exact ⟨⟨ha.le.not_gt,ha.ge⟩,⟨hb.le.not_gt,hb.ge⟩⟩

theorem joined (e : Scene θ d (2*t) h) (b : ℝ) :
    Drawn θ d h (notch θ d b t (plus θ d b t))
      (fun r => join (θ,r) d (b-2*t) (b+2*t)) := by
  refine e.draw (f := fun P => P (b-2*t) ∨ P (b+2*t))
    (pair e.base e.turn ..) ?_ (fun _ _ _ => Iff.rfl) ?_
  · intro P Q hp he
    exact he.imp (hp _ (e.inside b).1) (hp _ (e.inside b).2.2)
  intro r hr
  exact (plus_crossing e.base e.turn b t).meet_union (e.view hr) e.half_turn
    ((e.view hr).exit_pos ..) b

theorem met (e : Scene θ d (2*t) h) (b : ℝ) :
    Drawn θ d h (notch θ d b t (minus θ d b t))
      (fun r => cap (θ,r) d (b-2*t) ∩ cap (θ,r) d (b+2*t)) := by
  refine e.draw (f := fun P => P (b-2*t) ∧ P (b+2*t))
    ((single e.base e.turn _).inter (single e.base e.turn _)) ?_ (fun _ _ _ => Iff.rfl) ?_
  · intro P Q hp he
    exact ⟨hp _ (e.inside b).1 he.1,hp _ (e.inside b).2.2 he.2⟩
  intro r hr
  exact (minus_crossing e.base e.turn b t).meet_inter (e.view hr) e.half_turn
    (neg_lt_zero.mpr ((e.view hr).exit_pos ..)) b

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end

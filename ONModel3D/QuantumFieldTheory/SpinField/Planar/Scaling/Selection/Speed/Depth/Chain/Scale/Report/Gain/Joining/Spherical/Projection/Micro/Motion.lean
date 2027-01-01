module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Reversal

/-! Transport bounded test identities and magnetic reversal simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Filter Finset Real
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {u s Δ : ℝ}

open Mark (negative)
open Mark.Orbit (polarity push pull)
open Coordinate (turn_neg)

variable (hp : 0 ≤ F.protect) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l)
    (C : ℝ) (θ : Wide) (D : Spacing)

theorem polarity_restrict (w : Local F u) :
    polarity negative (restrictPlain hp hs a ha ht w).val = polarity negative w.val := by
  unfold restrictPlain
  split
  · rename_i hw
    refine prod_congr (show _ = (univ : Finset (Fin w.val.1)) from rfl) fun i _ => ?_
    rw [ite_eq_left (hw i)]
    exact ite_eq_left (show ((small hp w hs a ha ht hw).val.2 i).marks = 0 from rfl)
  rfl

theorem motion {K : ℝ} (hC : 0 < C) (hD : D.val = headroom (s/a.val) Δ C K θ.val)
    (hk : ∀ (w : Local F u) (hw : Plain w.val),
      Slot.size F (small hp w hs a ha ht hw).val ≤ Slot.size F w.val + w.val.1 * K) :
    ∃ Y : ℝ → Mass F u →L[ℝ] Mass F u, AnalyticAt ℝ Y Δ ∧ ∀ δ, |δ-Δ| < 1 →
      (∀ η : Wide, ∀ x y, Matches (F := F) (u := u) η D θ x y →
        Paired η hp hs a ha ht C θ.val δ x (Y δ y)) ∧
      ∀ y, push negative (Y δ y) = Y δ (push negative y) := by
  obtain ⟨Y,hY,hy⟩ := slide hp hs a ha ht C θ D hC hD hk
  refine ⟨Y,hY,fun δ hd => ⟨?_,?_⟩⟩
  · intro η x y hm L R h
    obtain ⟨P,hP,hp'⟩ := hy δ hd R
    refine (hm L P ?_).trans (hP y).symm
    intro w hw
    exact (h w hw).trans (point_slide hp hs a ha ht C θ D w hw (hp' w)).symm
  intro y
  apply N.ext
  intro R
  obtain ⟨P,hP,hp'⟩ := hy δ hd R
  obtain ⟨Q,hQ,hq⟩ := hy δ hd (pull negative R)
  rw [Mark.Orbit.eval_push,hQ,hP,Mark.Orbit.eval_push]
  refine congrArg (N.eval _ y) (Table.ext fun w => ?_)
  rw [hq,Mark.Orbit.pull_at,turn_neg,Mark.Orbit.pull_at,turn_neg,hp',
    polarity_restrict,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end

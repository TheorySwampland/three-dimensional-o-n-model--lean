module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.LocalPath.Motion
import Mathlib.Tactic

/-! A lift preserves membership in the joint center ball in both
directions. This keeps the fresh cutoff density exactly unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open Leaf (Side)
open Five.Angular (Flow)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C δ b K R : ℝ} {t : E → ℝ}

variable (G) (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool) (j : Spot.Site V E)

include h

theorem ball_iff (q : Base N V E) (e : E) :
    Fill.InBall C (Spot.move G C δ θ neg j q).2 e ↔ Fill.InBall C q.2 e := by
  by_cases he : Sum.inr e = j
  · subst j
    have hb := Disc.ball_lift C h.pos h.half θ neg (fun l => q.2 (e,l))
    rw [← Spot.at_center G e q C δ θ neg] at hb
    exact hb
  have ha (p : Bool) : (Spot.move G C δ θ neg j q).2 (e,p) = q.2 (e,p) :=
    LocalPath.value_off G C δ θ neg he q p
  rw [Fill.InBall, ha, ha]
  rfl

theorem eligible_iff (q : Base N V E) (K : ℝ) (n : Flow (Side E)) (e : E) :
    Label.Eligible C K n (Spot.move G C δ θ neg j q) e ↔ Label.Eligible C K n q e := by
  have hb := ball_iff G h θ neg j q e
  constructor
  · intro hv
    have hc := hb.mp hv.1.2
    exact ⟨⟨LocalPath.center_le (q := q) h.one hc, hc⟩, hv.2⟩
  intro hv
  have hc := hb.mpr hv.1.2
  exact ⟨⟨LocalPath.center_le (q := Spot.move G C δ θ neg j q) h.one hc, hc⟩, hv.2⟩

theorem fill_eq (I : Finset E) (q : Base N V E) :
    Fill.weight G.β C I (Spot.move G C δ θ neg j q).2 = Fill.weight G.β C I q.2 := by
  refine prod_congr rfl fun e _ => ?_
  have hb := ball_iff G h θ neg j q e
  unfold Fill.InBall at hb
  simp only [Fill.cap,hb]

theorem worldWeight_eq (I : Finset E) (y : World N V E m) (Δ R : ℝ) :
    Fill.worldWeight G Δ C R I (Spot.revise G C δ θ neg j y) = Fill.worldWeight G Δ C R I y := by
  simp only [Fill.worldWeight, Spot.revise, Prod.map_fst, Prod.map_snd, id_eq, fill_eq G h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Choose
end

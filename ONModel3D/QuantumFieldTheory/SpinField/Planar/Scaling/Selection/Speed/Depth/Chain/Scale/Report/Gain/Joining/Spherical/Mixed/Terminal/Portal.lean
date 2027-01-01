module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! No part of the interior area integral escapes the single
reserved physical ball, at either position of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

open Metric
variable {d s : ℝ} {j : Fin g.word.1}

theorem enclosed (h : Fit F)
    (hv : All (InteriorAt F g z K u) v) (i : Fin v.1) :
    radius ((v.2 i).center-u.1) ≤ 9*u.2.val ∧ (v.2 i).last F.ratio.val ≤ 9*u.2.val := by
  have hp := (v.2 i).last_pos F.ratio_ge
  have hr := Mobius.radius_nonneg ((v.2 i).center-u.1)
  constructor <;> linarith only [(hv i).2,hr,hp,le_mul_of_one_le_left hp.le h.one]

theorem interior_size (h : Fit F)
    (hv : All (InteriorAt F g z K u) v) :
    breadth F.ratio.val v.2 ≤ 18*u.2.val := by
  have hu : 0 < u.2.val := u.2.property
  apply Network.Volume.diameter_le _ _ (by positivity)
  · intro i
    linarith only [(enclosed h hv i).2,hu]
  intro i j
  have hd := Mobius.radius_sub_le (v.2 i).center u.1 (v.2 j).center
  rw [radius_flip u.1 (v.2 j).center] at hd
  linarith only [(enclosed h hv i).1,(enclosed h hv j).1,hd]

def inflation (K : ℝ) := (1+(18:ℝ)^2)^3 * K^3

theorem interior_gap (h : Fit F) (hk : 1 ≤ K) (hz : ‖z‖ = 1)
    (hj : g.point j = Atlas.chart z u.1)
    (hr : radius u.1 ≤ 2) (hu : u.2.val ≤ 1)
    (hd : 27*u.2.val ≤ d*g.finalScale F.ratio.val j)
    (hs : K*(18*u.2.val) ≤ s)
    (hv : All (InteriorAt F g z K u) v) :
    gaps v.2 (breadth F.ratio.val v.2) ≤ inflation K * part g s (region g d F.ratio.val j) := by
  have ht : Visits g z K v := fun i => (hv i).1
  refine ht.gap hk hz ?_ measurableSet_ball ?_ (interior_size h hv)
    (show 18*u.2.val ≤ 18 by linarith only [hu]) hs
  · intro i
    have ha := Mobius.radius_sub_le (v.2 i).center u.1 0
    rw [sub_zero,sub_zero] at ha
    linarith only [ha,hr,(enclosed h hv i).1,hu]
  intro i x hx
  apply mem_ball.mpr
  rw [hj]
  refine (dist_triangle x (Atlas.chart z (v.2 i).center) (Atlas.chart z u.1)).trans_lt ?_
  have hb := (Atlas.chart_short z (v.2 i).center u.1).trans (enclosed h hv i).1
  linarith only [mem_ball.mp hx,hb,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! The transformed larger destination aperture returns to the
original center at a radius between the old radius and one period
above it. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

theorem SpanAt.back (F : Frame κ) (i : ℕ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hq : q.1 ∈ Atlas.openDomain z w) :
    SpanAt F q (move w z (Book.sphere F.ratio (pitch F (move z w q)) i)) i := by
  rw [move_sphere]
  let c := (scale w z (change z w q.1)).val
  let y := (move z w q).2.val
  let y' := (pitch F (move z w q)).2.val
  have hc : 0 < c := (scale _ _ _).property
  have he : c*y = q.2.val :=
    congrArg Subtype.val ((scale_two hz hw hq z q.2).trans (scale_self z _ _))
  obtain ⟨h₁,h₂⟩ := pitch_range F (move z w q)
  have hp := pow_nonneg F.ratio.property.le i
  constructor
  · exact (compose hz hw hq z).trans (change_self z _)
  · change q.2.val * F.ratio.val^i ≤ c*y' * F.ratio.val^i
    exact mul_le_mul_of_nonneg_right (he.symm.trans_le (mul_le_mul_of_nonneg_left h₁ hc.le)) hp
  change c*y'*F.ratio.val^i ≤ _
  rw [← mul_assoc,← he]
  refine mul_le_mul_of_nonneg_right ?_ hp
  rw [mul_left_comm F.period]
  exact mul_le_mul_of_nonneg_left h₂ hc.le

theorem Edge.left (h : Edge z w q) : Edge z z q := ⟨h.1,h.1⟩

theorem Edge.smaller {v : Sphere} (h : Edge z w q) (hc : v.1 = q.1)
    (hs : v.2.val ≤ q.2.val) : Edge z w v := by
  unfold Edge
  rw [hc]
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (Atlas.unit_pos q.1).le) (by norm_num : (0:ℝ) ≤ 32)
  exact ⟨ht.trans h.1,ht.trans h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! A native aperture and its reserve. All scale assumptions here
are on the original center and the final physical radius. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

variable {j : Fin g.word.1} {d s : ℝ}

structure Portal (F : Frame κ) (g : Graph) (z w : Atlas.Space) (q : Sphere) (n : ℕ)
    (j : Fin g.word.1) (d K s : ℝ) : Prop where
  point : g.point j = Atlas.chart z q.1
  first : g.initialScale j ≤ q.2.val
  last : g.finalScale F.ratio.val j = Atlas.unit q.1 * (q.2.val*F.ratio.val^n)
  left : d*g.finalScale F.ratio.val j ≤ dist (g.point j) (-z)
  right : d/2*g.finalScale F.ratio.val j ≤ dist (g.point j) (-w)
  safe : 128*F.period ≤ d
  bounded : radius q.1 ≤ 2
  small : d*g.finalScale F.ratio.val j ≤ 1
  room : K*(36*F.period*g.finalScale F.ratio.val j) ≤ s

variable (hp : Portal F g z w q n j d K s)

theorem Portal.origin (hp : Portal F g z w q n j d K s) : Origin g z q :=
  ⟨_,hp.point,hp.first⟩

theorem Portal.native (hp : Portal F g z w q n j d K s) (hu : SpanAt F q u i) (hi : i ≤ n) :
    u.2.val ≤ 2*F.period*g.finalScale F.ratio.val j := by
  have hb := pow_le_pow_left₀ (Mobius.radius_nonneg _) hp.bounded 2
  have ht : 1 ≤ 2*Atlas.unit q.1 := by
    linarith only [Atlas.unit_eq q.1,mul_le_mul_of_nonneg_left hb (Atlas.unit_pos q.1).le]
  rw [hp.last]
  have hz := mul_le_mul_of_nonneg_right ht
    (mul_pos F.period_pos (mul_pos q.2.property (pow_pos F.ratio.property n))).le
  linarith only [hz,hu.high hi]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

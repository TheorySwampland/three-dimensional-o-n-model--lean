module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A true arc through the pivot pays for its deleted tip by a
display on the complementary arc. The containing frame, thickness
and curvature in the bound are independent of the angle of turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc
open Strong.Hinge (arc Display Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {a t s g : ℝ} {z : ℂ}

theorem Pin.display (p : Pin a t s g) :
    Display (axis (t+π)) (-a) (s/2) (4*g) (ball 0 s) (arc (axis t) a ∩ cone s g) := by
  refine ⟨?_,isOpen_ball,?_,(Strong.Hinge.arc_open _ _).inter (cone_open _ _),?_,?_⟩
  · change -(3/4:ℝ) ≤ 1
    norm_num
  · rw [Frame.disk,axis_base]
    intro z hz
    have h := Strong.Chord.near_bound (by norm_num : ‖(0:ℂ)‖ ≤ 1/10)
      (show s/2 ≤ 1/10 by linarith only [p.size.2]) hz
    rw [two_mul,add_halves] at h
    exact h
  · rw [Frame.disk,axis_base]
    intro z hz
    have h := Strong.Chord.contract z 0
    rw [sub_zero] at h
    exact h.trans_lt (show ‖z‖ < s/2/1000000 by linarith only [p.inner hz,p.tiny,p.pos])
  intro z hz
  rw [opposite_score]
  have he : 0 < (axis t).score a (stereo z) := hz.1
  refine ⟨neg_le_neg ?_,neg_nonpos.mpr he.le⟩
  have h : 4/(4+‖z‖^2) ≤ (1:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ‖z‖]
  rw [level_score]
  refine (mul_le_of_le_one_left (lower_iff.mp hz.1).le h).trans ?_
  exact (level_upper p.angle (p.bound hz.2)).trans (by linarith only [p.inner hz])

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {R Y : Set ℂ} {b : ℝ}

local notation "𝓜" => planeNet G.net

theorem swing_ball (t : ℝ) (r : ℝ) : swing (ball 0 r) t = ball 0 r := by
  ext z
  rw [swing,mem_preimage,mem_ball_zero_iff,mem_ball_zero_iff,spin_norm]

theorem Pin.price (p : Pin a t s g) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (he : R ∩ ball 0 (2*s) = arc (axis 0) a ∩ ball 0 (2*s))
    (hd : Disjoint Y (ball 0 (2*s))) (h : Paid x 𝓜 (s/2) (4*g) (-a) b) :
    tipCost x 𝓜 (swing R t) (swing Y t) (cone s g) (ENNReal.ofReal b) := by
  refine ⟨_,_,_,_,p.chip m hr,?_,?_,h _ _ _ p.display⟩
  · rw [← swing_ball t]
    exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hd hu hv
  have hh := congrArg (fun D => swing D t) he
  change swing R t ∩ swing (ball 0 (2*s)) t = swing (arc (axis 0) a) t ∩
    swing (ball 0 (2*s)) t at hh
  rwa [swing_ball,swing_arc] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

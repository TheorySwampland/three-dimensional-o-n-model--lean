module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Width.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transverse.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative data for a transverse circle. The local scale
is the distance to its marked points plus a positive cutoff.
The centre of the circle is also marked to allow an empty
intersection with the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut

open Filter Set Metric Refined.Transverse
open scoped Topology
open scoped Classical

def RoundAt (N : Set ℂ) (z : ℂ) (a : ℝ) : Prop :=
  ∃ p : ℂ, ∃ r : ℝ, a ≤ r ∧ dist z p = r ∧
    (N ∩ ball z a = ball p r ∩ ball z a ∨
      N ∩ ball z a = (closedBall p r)ᶜ ∩ ball z a)

structure Chart (N : Set ℂ) (c : ℂ) (d b : ℝ) (k : ℕ) where
  opened : IsOpen N
  cross : Crossing N c d
  pos : 0 < b
  slope : 1000*b*(1+cross.C) ≤ 1
  margin : 1000*b*d ≤ cross.margin
  count : cross.points.card ≤ k
  separated : ∀ z ∈ cross.points, ∀ w ∈ cross.points, z ≠ w → 100*b*d ≤ dist z w
  circle : ∀ z ∈ cross.points, RoundAt N z (100*b*d)

def number (k : ℕ) (b : ℝ) := k + 1 + ⌈1/b⌉₊

variable {N : Set ℂ} {c z : ℂ} {d b t : ℝ} {k : ℕ}

theorem RoundAt.patch (h : RoundAt N z t) (ht : 0 < t) : Patch N z := by
  obtain ⟨p,r,hr,he,hg⟩ := h
  exact ⟨p,r,ht.trans_le hr,he,t,ht,hg⟩

private theorem small (a d : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, a*b*d ≤ u := by
  have ht : Continuous (fun b : ℝ => a*b*d) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (ht.continuousWithinAt.tendsto.eventually_lt_const
    (show a*0*d < u by simpa using hu)).mono fun _ h => h.le

theorem chart (ho : IsOpen N) (f : Crossing N c d) :
    ∃ b : ℝ, Nonempty (Chart N c d b f.points.card) := by
  have hp : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ z ∈ f.points, RoundAt N z (100*b*d) := by
    refine (eventually_all_finset _).mpr fun z hz => ?_
    obtain ⟨p,r,hr,he,a,ha,hg⟩ := f.patch z hz
    filter_upwards [small 100 d hr,small 100 d ha] with b hb hd
    have shift (A : Set ℂ) (h : N ∩ ball z a = A ∩ ball z a) :
        N ∩ ball z (100*b*d) = A ∩ ball z (100*b*d) := by
      have H := congrArg (fun S => S ∩ ball z (100*b*d)) h
      simpa only [inter_assoc,inter_eq_self_of_subset_right (ball_subset_ball hd)] using H
    exact ⟨p,r,hb,he,hg.imp (shift _) (shift _)⟩
  have hs : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ z ∈ f.points, ∀ w ∈ f.points, z ≠ w → 100*b*d ≤ dist z w := by
    refine (eventually_all_finset _).mpr fun z _ => (eventually_all_finset _).mpr fun w _ => ?_
    by_cases he : z = w
    · exact .of_forall fun _ hn => (hn he).elim
    exact (small 100 d (dist_pos.mpr he)).mono fun _ h _ => h
  obtain ⟨b,hb,hm,hl,he,hr⟩ :=
    ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
      ((small 1000 d f.thin.1).and ((small 1000 (1+f.C) one_pos).and (hs.and hp)))).exists
  exact ⟨b,⟨⟨ho,f,hb,hl,hm,le_rfl,he,hr⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut
end

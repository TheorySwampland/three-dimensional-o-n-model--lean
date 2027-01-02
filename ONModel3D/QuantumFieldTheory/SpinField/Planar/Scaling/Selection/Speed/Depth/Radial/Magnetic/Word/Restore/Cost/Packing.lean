module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed physical spacing, distinct names have disjoint open balls. The metric in the gap integral is Euclidean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical

variable {I : Type} {z : I → Point 2} {R : I → ℝ}
    {T : Finset (ℕ × Site)} {j : ℕ} {a c u D : ℝ}

def patch (a : ℝ) (w : ℕ × Site) :=
  ball (Network.Volume.center (axis a w.2)) (a/2)

theorem disjoint_patch (ha : 0 < a) (hT : ∀ w ∈ T, w.1 = j) :
    (T : Set (ℕ × Site)).PairwiseDisjoint (patch a) := by
  intro w hw v hv hne
  have hs : w.2 ≠ v.2 := fun h => hne (Prod.ext ((hT w hw).trans (hT v hv).symm) h)
  have hd := Collision.norm_le_radius (axis a w.2 - axis a v.2)
  rw [← dist_eq_norm,axis_dist ha] at hd
  change a * dist w.2 v.2 ≤ radius (axis a w.2 - axis a v.2) at hd
  apply ball_disjoint_ball
  rw [dist_center]
  linarith only [hd,mul_le_mul_of_nonneg_left (lattice_gap hs) ha.le]

def Close (z : I → Point 2) (R : I → ℝ) (c a : ℝ) (x : Site) : Prop :=
  ∃ i, R i ≤ c*a ∧ 2*dist (axis a x) (z i) + a ≤ c*a

theorem covered (ha : 0 < a) (hu : c*a ≤ u) {w : ℕ × Site}
    (hw : Close z R c a w.2) : patch a w ⊆ Network.Volume.balls z R u := by
  obtain ⟨i,hR,hd⟩ := hw
  refine Set.Subset.trans ?_ (Network.Volume.ball_subset z R i (hR.trans hu))
  intro x hx
  have h := dist_triangle x (Network.Volume.center (axis a w.2)) (Network.Volume.center (z i))
  rw [dist_center] at h
  have hl := Collision.Ring.radius_le_two_norm (axis a w.2 - z i)
  rw [← dist_eq_norm] at hl
  change radius (axis a w.2 - z i) ≤ 2 * dist (axis a w.2) (z i) at hl
  change dist x (Network.Volume.center (axis a w.2)) < a/2 at hx
  exact mem_ball.mpr (by linarith only [hx,hd,ha,hu,h,hl])

theorem packing [Fintype I] (ha : 0 < a) (hu : c*a ≤ u)
    (hT : ∀ w ∈ T, w.1 = j) (hn : ∀ w ∈ T, Close z R c a w.2) :
    T.card * ((a/2)^3 * unitVolume) ≤ mass z R u := by
  have hs : (⋃ w ∈ T, patch a w) ⊆ Network.Volume.balls z R u :=
    Set.iUnion₂_subset fun w hw => covered ha hu (hn w hw)
  have hm := measureReal_mono hs (Network.Volume.mass_finite z R u).ne
  rw [measureReal_biUnion_finset (disjoint_patch ha hT)
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)] at hm
  simpa only [patch,Network.Volume.ball_volume _ (half_pos ha),sum_const,nsmul_eq_mul,mass] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end

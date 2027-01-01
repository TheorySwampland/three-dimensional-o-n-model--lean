module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Close the real oscillation estimate by splitting at one center-dependent radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


theorem variation (ha : 0 < a) (hX : 2000 ≤ X)
    (hH : 1 ≤ H) (hs : H ≤ X) (hβ : β ∈ Ioc (0:ℝ) (1/2))
    (hf : Bound F W f ω c a H X β) (hg : Bound F W k ω c a H X β)
    (hj : Suitable F 1 c J) (i : Fin 3)
    (hr : depth c < X → |reading F W a k ω (Trim.early F (X^2) J) i -
      reading F W a f ω (Trim.early F (X^2) J) i| ≤ (X^2)^77) :
    |reading F W a k ω J i - reading F W a f ω J i| ≤ X^160*depth c^(-3-β) := by
  have hx := hH.trans hs
  refine le_trans ?_ (cutoff hX (depth_one c) hβ)
  split
  · rename_i h
    have hb (z) : |Trim.late F (X^2) J z| ≤ 1 := by
      unfold Trim.late
      split
      · exact hj.elim (fun h => h.bound _) (fun h => (h z).trans (min_le_left ..))
      simp
    have hm (z) (hz : Trim.late F (X^2) J z ≠ 0) : X*depth c ≤ ‖F.position z‖ := by
      have he : X*depth c ≤ X^2 := by rw [sq]; gcongr
      unfold Trim.late at hz
      split at hz
      · exact he.trans (le_of_lt (by assumption))
      contradiction

    rw [allocation F W a k ω J i (X^2),allocation F W a f ω J i (X^2),add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hr h)
      (reduce ha hx hH hs (depth_one c) (hf.2 _ hb hm i) (hg.2 _ hb hm i)))
  rename_i h
  rw [zero_add]
  exact reduce ha hx hH hs (depth_one c) (hf.1 (le_of_not_gt h) _ hj i)
    (hg.1 (le_of_not_gt h) _ hj i)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

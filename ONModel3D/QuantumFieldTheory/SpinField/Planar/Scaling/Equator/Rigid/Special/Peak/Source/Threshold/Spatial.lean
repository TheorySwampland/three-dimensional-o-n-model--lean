module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single spatial Lipschitz bound works for every sufficiently
small skew. Beyond the compact support only pairs at distance less
than one need the derivative estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

def Modulus (C : ℝ) :=
  ∀ q : Point 2, ‖q‖ ≤ 1/100 → ∀ y, |Motion.localKernel q y| ≤ C ∧
    ∀ z, |Motion.localKernel q y-Motion.localKernel q z| ≤ C*dist y z

theorem modulus : ∃ C ≥ (1:ℝ), Modulus C := by
  let E := closedBall (0:Point 2) (1/100) ×ˢ closedBall (0:Point 2) 13
  let f := Function.uncurry Motion.localKernel
  have hs : IsCompact E := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc : Convex ℝ E := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hd : ContDiffOn ℝ 1 f E := by
    intro p hp
    have he : ‖p.1‖ ≤ 1/100 := by simpa only [mem_closedBall,dist_zero_right] using hp.1
    exact (localKernel_smooth he _).contDiffWithinAt
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero hc hs
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  let C := max 1 (max M L)
  have h₁ : 1 ≤ C := le_max_left ..
  have h₂ : M ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₃ : (L:ℝ) ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hp := zero_lt_one.trans_le h₁
  refine ⟨2*C,by linarith only [h₁],?_⟩
  intro q hq
  have he (y : Point 2) (hy : ‖y‖ ≤ 13) : (q,y) ∈ E := by
    simpa only [E,mem_prod,mem_closedBall,dist_zero_right] using And.intro hq hy
  have hb (y) : |Motion.localKernel q y| ≤ C := by
    by_cases h : ‖y‖ ≤ 13
    · exact (Real.norm_eq_abs _).ge.trans ((hM _ (he y h)).trans h₂)
    rw [localKernel_large _ (by linarith only [lt_of_not_ge h]),abs_zero]
    exact hp.le
  intro y
  refine ⟨by linarith only [hb y,hp],fun z => ?_⟩
  rcases le_total 1 (dist y z) with ha|ha
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ha)
    linarith only [abs_sub (Motion.localKernel q y) (Motion.localKernel q z),hb y,hb z]
  by_cases h : 12 ≤ ‖y‖ ∧ 12 ≤ ‖z‖
  · rw [localKernel_large _ h.1,localKernel_large _ h.2,sub_self,abs_zero]
    positivity
  have hh : |‖y‖-‖z‖| ≤ 1 :=
    (abs_norm_sub_norm_le y z).trans (by rwa [← dist_eq_norm])
  have hy : ‖y‖ ≤ 13 := by
    by_contra! hn
    exact h ⟨by linarith only [hn],by linarith only [hn,(abs_le.mp hh).2]⟩
  have hz : ‖z‖ ≤ 13 := by
    by_contra! hn
    exact h ⟨by linarith only [hn,(abs_le.mp hh).1],by linarith only [hn]⟩
  have hl := hL.dist_le_mul (q,y) (he _ hy) (q,z) (he _ hz)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hl
  rw [← Real.dist_eq]
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith only [h₃,hp]) dist_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end

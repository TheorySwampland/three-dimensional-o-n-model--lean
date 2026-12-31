module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Plan
import Mathlib.Tactic.Linarith

/-! Uniform commutation with small disks centered on the closed
belt follows from either one of the two strict margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Dyadic (step)
open Refined.Surface (State)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {A : VonNeumannAlgebra H} {κ b i o t r : ℝ} {c : ℂ} {T E : Set ℂ}

/-- The ball on which a local charge is tested must be allowed to
overlap the ends of the closed belt. -/
structure Room (M : Set ℂ → VonNeumannAlgebra H) (T : Set ℂ) (A : VonNeumannAlgebra H) : Prop where
  inside : M T ≤ A
  balls : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ closure T, M (ball z s) ≤ A

theorem inner_room (h : Seamless M) (i : ℝ) (c : ℂ) (hr : o < r) :
    Room M (ring c i o) (M (ball c r)) := by
  refine ⟨h.planar.isotone (sdiff_subset.trans (ball_subset_ball hr.le)),?_⟩
  filter_upwards [(eventually_lt_nhds (sub_pos.mpr hr)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs z hz
  have hn := mem_closedBall.mp (closure_ball_subset_closedBall (closure_mono sdiff_subset hz))
  exact h.planar.isotone fun v hv => mem_ball.mpr
    (by linarith only [dist_triangle v z c,mem_ball.mp hv,hn,hs])

theorem outer_room (h : Seamless M) (o : ℝ) (c : ℂ) (hr : r < i) :
    Room M (ring c i o) (M (ball c r)).commutant := by
  have he : ring c i o ⊆ (ball c i)ᶜ := fun _ hz hu => hz.2 (subset_closure hu)
  refine ⟨h.planar.locality (disjoint_compl_left.mono he (ball_subset_ball hr.le)),?_⟩
  filter_upwards [(eventually_lt_nhds (sub_pos.mpr hr)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs z hz
  have hn : i ≤ dist z c := le_of_not_gt fun ht =>
    closure_minimal he isOpen_ball.isClosed_compl hz (mem_ball.mpr ht)
  refine h.planar.locality (disjoint_left.mpr fun v hv hu => ?_)
  linarith only [dist_triangle z v c,dist_comm z v,mem_ball.mp hv,mem_ball.mp hu,hn,hs]

def Prices (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (T : Set ℂ)
    (A : VonNeumannAlgebra H) : Prop :=
  ∀ Y ∈ A.commutant, ‖Y Ω‖ = 1 → Decay M (Y Ω) Ω T

theorem Room.plan (h : Room M T A) (hΩ : ‖Ω‖ = 1)
    (hv : Read.Dyadic.Detects M Ω) (hp : Prices M Ω T A)
    (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2) (he : Select.Aligned κ t E)
    (hx : Blend.Prepared A Ω x) :
    Plan M (Local.ray Ω x) Ω κ (step t) E T := by
  have hn := (Local.ray_spec hΩ x).unit
  have hs : Blend.Prepared A Ω (Local.ray Ω x) := by
    by_cases hz : x = 0
    · rw [Local.ray,ite_eq_left hz]
      exact ⟨1,one_mem _,by simp⟩
    rw [← (Local.ray_spec hΩ x).given hz]
    exact hx.smul _
  obtain ⟨Y,hY,hx'⟩ := hs
  rw [hx'] at hn ⊢
  exact prepare ht hk he hv hn (h.balls.mono fun s hs z hz =>
    anti (hs z (subset_closure hz)) hY) (hp Y hY hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end

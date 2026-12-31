module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Window.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The same shifted pair lies in the heat-budget annulus centered at the test bond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act act_sub act_join act_box norm_act zero zero_act)

variable {s : ℝ}

open Critical.Interaction (radius)

theorem radius_range (hs : 0 < s) (hn : 0 < n)
    (hx : ‖x‖ ∈ Set.Icc (3*s*n) (40*s*n)) :
    radius (position (reciprocal n hn) x) ∈
      Set.Icc (s / (((128:ℕ):ℝ)+1)) (s * (((128:ℕ):ℝ)+1)) := by
  have he : ‖position (reciprocal n hn) x‖ = (n:ℝ)⁻¹ * ‖x‖ := norm_sample_site _ _
  have hl := Collision.norm_le_radius (position (reciprocal n hn) x)
  have hu := Collision.Ring.radius_le_two_norm (position (reciprocal n hn) x)
  rw [he] at hl hu
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ : 3*s ≤ (n:ℝ)⁻¹ * ‖x‖ := (le_inv_mul_iff₀ hn').mpr
    (by linarith only [hx.1])
  have h₂ : (n:ℝ)⁻¹ * ‖x‖ ≤ 40*s := (inv_mul_le_iff₀ hn').mpr
    (by linarith only [hx.2])
  constructor
  · push_cast; linarith only [h₁,hl,hs]
  · push_cast; linarith only [h₂,hu,hs]

theorem Shell.annulus (h : Shell s n a b) (hs : 32 ≤ s) (hn : 0 < n)
    (hz : z ∈ box (width s*n)) :
    Annulus 128 s (locate (reciprocal n hn) (a-z,b-z)) := by
  have hs' : 0 < s := by linarith only [hs]
  have h₀ : 0 < s*n := mul_pos hs' (Nat.cast_pos.mpr hn)
  have leg (x : Site) (hx : ‖x‖ ∈ Set.Icc (10*s*n) (20*s*n)) :
      ‖x-z‖ ∈ Set.Icc (3*s*n) (40*s*n) := by
    have he := shifted_norm hs hx hz
    exact ⟨by linarith only [he.1,h₀],by linarith only [he.2,h₀]⟩
  refine ⟨radius_range hs' hn (leg _ h.left),radius_range hs' hn (leg _ h.right),?_⟩
  simp only [locate,← position_difference,sub_sub_sub_cancel_right]
  exact radius_range hs' hn ⟨h.gap,by linarith only [h.left.2,h.right.2,norm_sub_le a b]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

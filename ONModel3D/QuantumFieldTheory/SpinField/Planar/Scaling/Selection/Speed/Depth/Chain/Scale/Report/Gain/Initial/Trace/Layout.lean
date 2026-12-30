module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One polynomial in the inverse scale logarithm dominates all the sizes. Depth retains the sharper linear bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open Real

variable {ν : ProbabilityMeasure Ω} {η : ℝ} {M : ℕ}

namespace Rate

variable (u : Rate ν η M)

theorem poly_radius (m t : ℕ) : Poly fun d => (radius m t (u.h d):ℝ) := by
  simp only [radius,combine,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact ((u.poly.mul (Poly.const (Nat.cast_nonneg (width m)))).add
    (Poly.const (Nat.cast_nonneg m))).add (((Poly.const zero_le_two).mul
      ((Poly.const (Nat.cast_nonneg t)).mul u.poly)).add (Poly.const zero_le_one))

private theorem poly_volume {f : ℝ → ℕ} (hf : Poly fun d => (f d:ℝ)) :
    Poly fun d => (volume (f d):ℝ) := by
  simp only [volume,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow]
  exact (((Poly.const zero_le_two).mul hf).add (Poly.const zero_le_one)).pow 3

theorem poly_factor (t : ℕ) : Poly fun d => (factor t (u.h d):ℝ) := by
  apply poly_volume (f := fun d => 2*(t*u.h d))
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact (Poly.const zero_le_two).mul ((Poly.const (Nat.cast_nonneg t)).mul u.poly)

theorem layout (m t : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ J : ℕ, ∀ᶠ d in 𝓝[>] (0:ℝ),
      (u.h d:ℝ) ≤ C*(1-log d) ∧
      Frame t (radius m t (u.h d)) (u.h d) d (C*(1-log d)^J) := by
  obtain ⟨B,hB,hlin⟩ := u.linear
  have hR := u.poly_radius m t
  have hV := poly_volume hR
  have hF := (Poly.const (by norm_num : (0:ℝ) ≤ 10000)).mul (u.poly_factor t)
  have hT := u.poly.mul (Poly.const (Nat.cast_nonneg t))
  have hCost := u.poly.mul ((Poly.const (Nat.cast_nonneg t)).mul hF)
  obtain ⟨C,hC,J,hbig⟩ := ((((Poly.const zero_le_one).add hR).add hV).add hT).add hCost
  refine ⟨max B C,hB.trans (le_max_left _ _),J,?_⟩
  filter_upwards [close_to_zero one_pos,hlin,u.reaches,hbig,
    hF.absorb (by norm_num : (0:ℝ) < 1/90),hT.absorb one_pos] with d hd hlin htop hh hcap hm
  rw [Real.rpow_one] at hm
  have hl := zero_le_one.trans (log_large hd.1 hd.2.le)
  have hu := hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right B C) (pow_nonneg hl J))
  have h₁ := Nat.cast_nonneg (α := ℝ) (radius m t (u.h d))
  have h₂ := Nat.cast_nonneg (α := ℝ) (volume (radius m t (u.h d)))
  have h₃ : 0 ≤ (u.h d:ℝ)*t := by positivity
  have h₄ : 0 ≤ (u.h d:ℝ)*(t*(10000*(factor t (u.h d):ℝ))) := by positivity
  refine ⟨hlin.trans (mul_le_mul_of_nonneg_right (le_max_left B C) hl),
    hd.1,hd.2.le,htop,?_,?_,?_,?_,hcap,hm⟩ <;> linarith only [hu,h₁,h₂,h₃,h₄]

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end

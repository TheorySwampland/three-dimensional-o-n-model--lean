module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Elevation.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Projected
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The local predictor stays at a fixed fraction of the actual diameter, even when the starting sensor has only polynomial size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1500000

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Block (width width_pos center region)
open TreeJet (Kernel)
open TreeJet.Layout (Room diameter bias)
open TreeJet.Elevation (height)
open Recovery.Layer.Band.Tree (combine iterate)
open Real Finset Filter
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n₀ L r : ℕ} {p x y : Site} {a : Signal.Mark} {ρ q : Spacing}
    {C D δ η : ℝ}
local notation "z" => center 0 L (Prod.fst a)
local notation "t" => diameter ρ a
local notation "wall" => (diameter ρ a * width L)
local notation "ring" => TreeJet.Layout.sensor m N ρ j a

theorem large (h : Layout.Placed m N j d p) : 320 ≤ d := by
  have hj := (Nat.le_mul_of_pos_right 25 (width_pos m)).trans h.large
  have hh : 25 ≤ Survey.thickness 4 (j^N) :=
    hj.trans ((Nat.le_self_pow (by have := h.exponent; omega : N ≠ 0) j).trans
      ((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)))
  have hs := (Nat.le_mul_of_pos_left _ (width_pos m)).trans h.room.fits
  omega

theorem strength (hd : 320 ≤ d) (L : ℕ) : 2 ≤ height L d := by
  have h := TreeJet.Elevation.wide hd L
  have hw := width_pos L
  omega

theorem aligned (hy : dist z y ≤ 10*(width L:ℝ)) :
    TreeJet.Layout.Aligned L t wall a.1 y :=
  ⟨hy,by rw [mul_comm (width L)]; omega⟩

theorem size (hρ : ρ.val ≤ 1) (hd : 320 ≤ t)
    (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 2) :
    height L t ≤ meshRadius q ∧
    (meshRadius q:ℝ) ≤ TreeJet.Elevation.price ρ * height L t := by
  have hd₁ := (TreeJet.Layout.diameter_le ρ a).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hd₂ : 16*(t/16) ≤ a.2.1 := (Nat.mul_div_le t 16).trans (Nat.cast_le.mp hd₁)
  have hd₃ : a.2.1 ≤ ⌈32/ρ.val⌉₊ * (t/16) := by
    have hp : ρ.val*a.2.1 < (t:ℝ)+1 := Nat.lt_floor_add_one _
    have ht : t+1 ≤ 32*(t/16) := by omega
    have hu : (t:ℝ)+1 ≤ 32*(↑(t/16:ℕ):ℝ) := by exact_mod_cast ht
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (32/ρ.val)) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ ρ.property,mul_comm]
    exact hp.le.trans hu
  have he := Nat.mul_le_mul_right (width L) hd₂
  have hf := Nat.mul_le_mul_right (width L) hd₃
  rw [mul_assoc] at he hf
  have he' : 16*(height L t:ℝ) ≤ a.2.1 * (width L:ℝ) := by exact_mod_cast he
  have hf' : (a.2.1:ℝ) * width L ≤ (⌈32/ρ.val⌉₊:ℝ) * height L t := by exact_mod_cast hf
  have hl : (0:ℝ) < width L := Nat.cast_pos.mpr (width_pos L)
  have hw : (20:ℝ)*width L ≤ height L t := by exact_mod_cast TreeJet.Elevation.wide hd L
  have hx := mul_le_mul_of_nonneg_right hq (abs_nonneg (width L:ℝ))
  rw [← abs_mul] at hx
  simp only [abs_of_pos hl,sub_mul,div_mul_cancel₀ _ hl.ne'] at hx
  have h₀ : 1 ≤ (width L:ℝ) := Nat.one_le_cast.mpr (width_pos L)
  have h₁ : 1 ≤ q.val⁻¹ := by linarith only [(abs_le.mp hx).1,he',hw,h₀]
  have hm : meshRadius q = ⌊q.val⁻¹⌋₊ := max_eq_right ((Nat.one_le_floor_iff _).mpr h₁)
  rw [hm,TreeJet.Elevation.price]
  exact ⟨Nat.le_floor (by linarith only [he',hw,h₀,(abs_le.mp hx).1]),
    (Nat.floor_le (zero_le_one.trans h₁)).trans
      (by linarith only [hf',hw,h₀,(abs_le.mp hx).2])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end

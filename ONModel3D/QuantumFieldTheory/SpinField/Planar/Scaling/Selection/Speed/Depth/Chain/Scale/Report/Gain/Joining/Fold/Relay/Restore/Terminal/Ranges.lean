module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Check the same true diameter against either the original reference pair or the first parent pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open TreeJet.Elevation (price height)
open Survey (axis)

structure Ranges (r q : Spacing) (l n D : ℕ) (K : ℝ) : Prop where
  wide : Real.sqrt r.val * (10*width l) ≤ n
  left : 16*n ≤ D*width l
  right : ((D*width l:ℕ):ℝ) ≤ K*n
  mesh : n ≤ meshRadius q
  high : (meshRadius q:ℝ) ≤ K*n
  adjacent : axis (meshRadius q) - axis (D*width l) ∈ box (10*width l)

def start (m : ℕ) (ρ τ : Spacing) : ℝ := 320 * width m / (ρ.val*τ.val)

theorem wide (h : Layout.Zone m N j p R ρ τ r)
    (hs : start m ρ τ ≤ Real.sqrt r.val) (hw : width l ≤ width m * width L) :
    Real.sqrt r.val * (10*width l) ≤ height L (Layout.diameter ρ τ r) := by
  let d := Layout.diameter ρ τ r
  have hd : 320 ≤ d := Restore.large (h.foot (x := 0) (by simp [QFTInfra.Foundation.radius]))
  have h₁ : (d:ℝ)+2 ≤ 32 * (↑(d/16:ℕ):ℝ) := by exact_mod_cast (by omega : d+2 ≤ 32*(d/16))
  have h₂ : ρ.val * Layout.height τ r < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : ρ.val*τ.val*r.val ≤ 32 * (↑(d/16:ℕ):ℝ) := by
    linarith only [h₁,h₂,h.unit_le,mul_le_mul_of_nonneg_left (Layout.le_height τ r).le ρ.property.le]
  have h₄ : 320*(width m:ℝ) ≤ Real.sqrt r.val*(ρ.val*τ.val) :=
    (div_le_iff₀ (mul_pos ρ.property τ.property)).mp hs
  have h₅ : 320*(width m:ℝ)*Real.sqrt r.val ≤ 32*(↑(d/16:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_right h₄ (sqrt_nonneg _)).trans ?_
    rw [mul_right_comm,← sq,Real.sq_sqrt r.property.le,mul_comm]
    exact h₃
  have hv : (width l:ℝ) ≤ width m * (width L:ℝ) := by exact_mod_cast hw
  change _ ≤ ((d/16*width L:ℕ):ℝ)
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hv (sqrt_nonneg r.val),
    mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α := ℝ) (width L))]

theorem range_of_offset (hw : Real.sqrt r.val * (10*width l) ≤ n) (hr : 1 ≤ r.val)
    (hm : n ≤ meshRadius q) (hn : (meshRadius q:ℝ) ≤ K*n)
    (hl : 16*n ≤ D*width l) (hq : |q.val⁻¹ / width l - (D:ℝ)| ≤ 2) :
    Ranges r q l n D (K+1) := by
  have h₀ : 10*(width l:ℝ) ≤ n :=
    (le_mul_of_one_le_left (by positivity) ((show (1:ℝ) = Real.sqrt 1 by simp).trans_le
      (Real.sqrt_le_sqrt hr))).trans hw
  have h₁ : 0 < (width l:ℝ) := Nat.cast_pos.mpr (width_pos l)
  have h₂ : 1 ≤ (width l:ℝ) := Nat.one_le_cast.mpr (width_pos l)
  have h₃ := mul_le_mul_of_nonneg_right hq (abs_nonneg (width l:ℝ))
  rw [← abs_mul] at h₃
  simp only [abs_of_pos h₁,sub_mul,div_mul_cancel₀ _ h₁.ne'] at h₃
  have h₄ : 16*(n:ℝ) ≤ D*(width l:ℝ) := by exact_mod_cast hl
  have h₅ : 1 ≤ q.val⁻¹ := by linarith only [h₀,h₂,h₄,(abs_le.mp h₃).1]
  have h₆ : meshRadius q = ⌊q.val⁻¹⌋₊ := max_eq_right ((Nat.one_le_floor_iff _).mpr h₅)
  have hh : q.val⁻¹ < (meshRadius q:ℝ)+1 := by rw [h₆]; exact Nat.lt_floor_add_one _
  have hu : (meshRadius q:ℝ) ≤ q.val⁻¹ := by rw [h₆]; exact Nat.floor_le (zero_le_one.trans h₅)
  refine ⟨hw,hl,?_,hm,hn.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)),?_⟩
  · rw [Nat.cast_mul]
    linarith only [hn,hh,h₀,h₂,(abs_le.mp h₃).1]
  rw [mem_box_norm,Magnet.axis_distance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact abs_le.mpr ⟨by linarith only [hh,h₂,(abs_le.mp h₃).1],
    by linarith only [hu,h₂,(abs_le.mp h₃).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end

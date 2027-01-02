module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Locations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place every inner template on its true lattice sites, with a common reporting annulus over the full signed range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

open Survey (thickness)
open Relay.Layout (Placed size)
open Density.Outward (Place)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
variable {C d r n₀ : ℕ}

variable (h : Room F m C r n₀ j) (hs : Range F j g)
local notation "a₀" => Signal.step F j
local notation "d₀" => unit F a₀ g
local notation "l₀" => diameter a₀ g

include h hs

theorem Room.upper : (scale a₀ g) ≤ ((width m^(2*j):ℕ):ℝ) := by
  rw [Nat.cast_pow,← h.width_eq]
  exact hs.high

theorem Room.sizes : width m^(j/2) ≤ l₀ ∧ n₀ ≤ l₀ ∧ 1 ≤ l₀ := by
  have hl : ((width m^(j/2):ℕ):ℝ) ≤ scale a₀ g := by
    rw [Nat.cast_pow,← h.width_eq]
    exact hs.low
  have h₀ : width m^(j/2) ≤ l₀ := Nat.cast_le (α := ℝ) |>.mp
    (hl.trans (by linarith only [hs.one,(diameter_bound hs.one).1]))
  exact ⟨h₀,h.lower.trans h₀,(Nat.pow_pos (width_pos m)).trans_le h₀⟩

theorem Room.layout : Placed m r (C*(2*j)) l₀ 0 := by
  have hj := Nat.le_mul_of_pos_left (2*j) h.multiplier
  refine ⟨h.level,h.large.trans hj,⟨h.base,h.inner.trans (h.sizes hs).1⟩,?_⟩
  rw [norm_zero,zero_add,size,Nat.cast_mul]
  have hc : 17 ≤ ((C*(2*j):ℕ):ℝ) := by
    exact_mod_cast (show 17 ≤ C*(2*j) by have := h.large; have := h.base; omega)
  exact (diameter_bound hs.one).2.trans
    (mul_le_mul hc ((h.upper hs).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right
      (width_pos m) hj))) (scale_pos ..).le (Nat.cast_nonneg _))

theorem Room.enough :
    16*(width m*(32*thickness 4 (2*C*(2*j)))) ≤ d₀ ∧ 1 ≤ d₀ := by
  have hp := h.legs.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right hs.low F.ends.unit.property.le))
  rw [scale,div_mul_eq_mul_div] at hp
  have ht : 0 < thickness 4 (2*C*(2*j)) :=
    pow_pos (lt_of_lt_of_le one_pos (le_max_left ..)) _
  have hm := width_pos m
  exact ⟨hp,(show 1 ≤ 16*(width m*(32*thickness 4 (2*C*(2*j)))) from
    Nat.succ_le_of_lt (by positivity)).trans hp⟩

theorem Room.locations (hf : Flow.Fit F) (i : Fin F.ends.count) :
    Template.Locations m C (2*j) d₀ l₀ (sites F a₀ g i) := by
  have hd : (d₀:ℝ) ≤ scale a₀ g := (length a₀ g F).1.trans
    (mul_le_of_le_one_right (scale_pos ..).le hf.unit_le)
  refine ⟨fun u => ⟨h.multiplier,h.base,h.large,(h.enough hs).1,?_,?_⟩,fun u => ?_,
    apart hf (h.enough hs).2 i⟩
  · exact (Nat.cast_le (α := ℝ) |>.mp (hd.trans (h.upper hs))).trans
      (Nat.le_mul_of_pos_left _ (width_pos m))
  · have hh : 2*width m^(2*j) ≤ (1+10*width m)*width m^(2*j) :=
      Nat.mul_le_mul_right _ (by have := h.base; omega)
    refine (placed hf _ _ i u).trans (le_trans ?_ (Nat.cast_le.mpr hh))
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h.upper hs,hs.one]
  linarith only [placed hf a₀ g i u,hd,(diameter_bound hs.one).1,hs.one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end

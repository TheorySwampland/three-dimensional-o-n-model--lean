module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose three centers strictly inside the disk. Truncating their distance readings away from the belt prevents a level circle from passing through the inversion pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Corner (circle)
open Cap.Window (ring)
open scoped Topology

variable {c z x y : ℂ} {b i o r s : ℝ} {A B : Set ℂ}

local notation "φ" => circle c b
local notation "T" => ring c i o

open Refined.Cell (envelope)
open Refined.Section (Axis axis_norm)
open Refined.Congruence (Pencil)

variable {d e : ℂ} {t a : ℝ} {σ : Bool}

def lower (b : ℝ) := 55/100*b
def upper (b : ℝ) := 141/100*b
def band (b : ℝ) := Ioc (lower b) (upper b)
def delta (b : ℝ) (d : ℂ) := (b/15) • d
def axis (c : ℂ) (b : ℝ) (d : ℂ) := c + delta b d
def move (c : ℂ) (b : ℝ) (σ : Bool) (z : ℂ) := if σ then circle c b z else z

open scoped Classical in
def raw (c : ℂ) (b : ℝ) (σ : Bool) (d z : ℂ) :=
  if σ ∧ z = c then upper b else dist (move c b σ z) (axis c b d)

def label (c : ℂ) (b : ℝ) (σ : Bool) (d z : ℂ) :=
  max (lower b) (min (upper b) (raw c b σ d z))

theorem delta_bound (hb : 0 < b) (hd : Axis d) : ‖delta b d‖ ≤ 2/5*b := by
  rw [delta,norm_smul,Real.norm_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (axis_norm hd) hb.le]

theorem axis_dist (c d : ℂ) (b : ℝ) : dist (axis c b d) c = ‖delta b d‖ := by
  rw [axis,dist_eq_norm,add_sub_cancel_left]

theorem label_range (hb : 0 < b) (hl : b < 2) (c d z : ℂ) (σ : Bool) :
    0 ≤ label c b σ d z ∧ label c b σ d z ≤ 12 := by
  unfold label lower upper
  exact ⟨le_max_of_le_left (by positivity),max_le (by linarith only [hl])
    (min_le_of_left_le (by linarith only [hl]))⟩

theorem level (ht : t ∈ band b) (c d z : ℂ) (σ : Bool) :
    label c b σ d z < t ↔ raw c b σ d z < t := by
  rw [label,max_lt_iff,min_lt_iff,or_iff_right (not_lt.mpr ht.2),and_iff_right ht.1]

namespace Narrow

variable (h : Narrow b i o)
include h

theorem moved (hz : z ∈ T) (σ : Bool) : move c b σ z ∈ T := by
  cases σ
  · exact hz
  exact h.image_mem hz

theorem near (hz : z ∈ T) (hd : Axis d) :
    Swap.lower b < dist z (axis c b d) ∧ dist z (axis c b d) < Swap.upper b := by
  have hv := h.bound hz
  have hl := delta_bound h.positive hd
  have hh := dist_triangle z c (axis c b d)
  rw [dist_comm c,axis_dist] at hh
  unfold Swap.lower Swap.upper
  constructor <;> linarith only [hv.1,hv.2,hl,h.positive,hh,
    dist_triangle z (axis c b d) c,axis_dist c d b]

theorem actual (hz : z ∈ T) (hd : Axis d) (σ : Bool) :
    label c b σ d z = dist (move c b σ z) (axis c b d) := by
  have he : z ≠ c := fun h₀ => h.avoids (h₀ ▸ hz)
  have hv := h.near (h.moved hz σ) hd
  rw [label,raw,ite_eq_right (fun h => he h.2),min_eq_right hv.2.le,max_eq_right hv.1.le]

end Narrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end

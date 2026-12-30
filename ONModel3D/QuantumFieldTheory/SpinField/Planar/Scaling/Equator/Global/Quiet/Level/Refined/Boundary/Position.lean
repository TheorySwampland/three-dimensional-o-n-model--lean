module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Grid
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Point positions for lifted strips. We use the points of the
common refinement as representatives for both grids. Each label
therefore approximates a distance measured in the same plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Set Metric
open Refined.Valuation

variable {ι : Type*}
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

open Refined.Refinement (lift)
open Refined.Cell (grid strip anchor Fine)

variable {z : ι → ℂ} {s t : ℝ} {u v : ℂ} {D : ι → Set ℂ} {F : Set ℂ}

def Located (a : Strips ι) (z : ι → ℂ) (X : Finset ι) (s : ℝ) (c : ℂ) : Prop :=
  ∀ i ∈ X, |dist (z i) c - (a.label i:ℝ)*s| ≤ 2*s

structure Position (p : Grid ι) (z : ι → ℂ) (X : Finset ι) (s : ℝ) : Prop where
  pos : 0 < s
  x : Located p.x z X s 0
  y : Located p.y z X s 6
  zed : Located p.z z X s (6*Complex.I)
  size : ∀ i ∈ X, ∀ j ∈ X, ¬p.separated i j → dist (z i) (z j) ≤ 18*s

theorem nearby_label (h : Located a z X s u) (hs : 0 < s) (hi : i ∈ X)
    (hv : |dist v u - (k:ℝ)*s| ≤ 2*s) (hd : dist (z i) v ≤ 36*s) :
    a.label i ≤ k+40 ∧ k ≤ a.label i+40 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h i hi)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  have he : (a.label i:ℝ) ≤ (k:ℝ)+40 :=
    (mul_le_mul_iff_left₀ hs).mp (by linarith only [h₁,h₄,hd,dist_triangle (z i) v u])
  have hf : (k:ℝ) ≤ (a.label i:ℝ)+40 :=
    (mul_le_mul_iff_left₀ hs).mp (by linarith only [h₂,h₃,hd,dist_triangle v (z i) u,dist_comm v (z i)])
  exact ⟨by exact_mod_cast he,by exact_mod_cast hf⟩

theorem Position.fits (h : Position p z X s) (k : Position q z X t) (hs : s ≤ 2*t) :
    Fits p q X 40 := by
  intro i hi j hj he
  have hd : dist (z j) (z i) ≤ 36*t :=
    by linarith only [h.size _ hi _ hj he,hs,dist_comm (z j) (z i)]
  exact ⟨nearby_label k.x k.pos hj (k.x i hi) hd,nearby_label k.y k.pos hj (k.y i hi) hd,
    nearby_label k.zed k.pos hj (k.zed i hi) hd⟩

def digits (s : ℝ) (u : ℂ) : ℕ × ℕ × ℕ :=
  (⌊dist u 0/s⌋₊,⌊dist u 6/s⌋₊,⌊dist u (6*Complex.I)/s⌋₊)

theorem Position.near (h : Position p z X s) (hi : i ∈ X) (hd : dist (z i) u ≤ 36*s) :
    nearby p (digits s u) 40 i := by
  have he (v : ℂ) : |dist u v - (⌊dist u v/s⌋₊:ℝ)*s| ≤ 2*s := by
    have h₁ := (le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg (dist_nonneg : 0 ≤ dist u v) h.pos.le))
    have h₂ := (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one (dist u v/s))
    exact abs_le.mpr ⟨by linarith only [h₁,h.pos],by linarith only [h₂,h.pos]⟩
  exact ⟨nearby_label h.x h.pos hi (he _) hd,nearby_label h.y h.pos hi (he _) hd,
    nearby_label h.zed h.pos hi (he _) hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

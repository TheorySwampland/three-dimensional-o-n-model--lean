module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Offset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Retain only nonconstant levels in the support. Their radii and pairwise distances satisfy the separation requirement for the fourth power of the mesh. -/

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

open Refined.Congruence (Catalog Test source source_catalog encode old straight count dodge)
open Refined.Reading (axisCenter)
open Refined.Dyadic (Spaced)
open scoped Classical

variable {m R : ℝ} {K : Finset (ℂ × ℝ)}

def drawn (c : ℂ) (b : ℝ) (σ : Bool) (m : ℝ) : Set (ℂ × ℝ) :=
  {w | ∃ d, Axis d ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ)*m ∈ band b ∧ w = frame c b σ d (k*m)}

theorem catalog (hb : 0 < b) (hl : b < 2) (hc : ‖c‖ ≤ 2)
    (hs : 0 < s) (hu : s ≤ 1/2) (hi : s ≤ b/5) (hm : s ≤ m) (hr : 24 ≤ R)
    (σ : Bool) : Catalog s R (drawn c b σ m) := by
  have hh : 2*s^4 ≤ s := by
    have h := pow_le_pow_of_le_one hs.le (by linarith only [hu] : s ≤ 1) (by decide : 2 ≤ 4)
    linarith only [h,mul_le_mul_of_nonneg_right hu hs.le]
  constructor
  · rintro _ ⟨d,hd,k,hk,hv,rfl⟩
    obtain ⟨h₁,h₂⟩ := bound hb hl hc hd hv σ
    exact ⟨h₁.trans hr,h₂.trans hr⟩
  · rintro _ ⟨d,hd,k,hk,hv,rfl⟩
    have he : m ≤ (k:ℝ)*m := le_mul_of_one_le_left (hs.le.trans hm)
      (by exact_mod_cast (show 1 ≤ k from hk))
    linarith only [hh,hm,he,radius hb hd hv c σ]
  rintro _ ⟨d,hd,k,hk,hv,rfl⟩ _ ⟨e,he,l,hl,hw,rfl⟩ hn
  by_cases hf : d = e
  · subst e
    have ht : k ≠ l := fun h => hn (by rw [h])
    have ha := spread hb hd hv hw c σ
    rcases ht.lt_or_gt with h|h
    · have hu : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l from h)
      linarith only [hh,hm,ha,mul_le_mul_of_nonneg_right hu (hs.le.trans hm),
        neg_le_abs ((k:ℝ)*m - l*m)]
    have hu : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k from h)
    linarith only [hh,hm,ha,mul_le_mul_of_nonneg_right hu (hs.le.trans hm),
      le_abs_self ((k:ℝ)*m - l*m)]
  linarith only [hh,hs,hi,separate hb hd he hf hv hw c σ]

def support (K : Finset (ℂ × ℝ)) (c : ℂ) (b : ℝ) (σ : Bool) (a m : ℝ) :=
  source K a ∪ drawn c b σ m

structure Clearance (K : Finset (ℂ × ℝ)) (c : ℂ) (b : ℝ) (σ : Bool) (a m s R : ℝ) : Prop where
  pos : 0 < s
  small : 100*s ≤ 1
  first : a ∈ Icc s (2*s)
  second : m ∈ Icc s (2*s)
  separated : Catalog s R (support K c b σ a m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end

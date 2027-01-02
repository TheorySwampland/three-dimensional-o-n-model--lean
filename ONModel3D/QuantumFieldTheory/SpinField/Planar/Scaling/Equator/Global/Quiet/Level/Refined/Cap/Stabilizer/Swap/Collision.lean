module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Catalog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A collision with an old circle can rule out only one of the trial spacings on each side. -/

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

def collision (K : Finset (ℂ × ℝ)) (c : ℂ) (b : ℝ) (σ : Bool) (s a : ℝ)
    (j : Test s K) (m : ℝ) : Prop :=
  let d := axisCenter j.2.1
  let k := j.2.2.val
  Axis d ∧ 0 < k ∧ (k:ℝ)*m ∈ band b ∧
    dist (old s a K j.1) (frame c b σ d (k*m)) < s^4

theorem width (hb : 0 < b) (K : Finset (ℂ × ℝ)) (c : ℂ) (σ : Bool) (s a : ℝ)
    (j : Test s K) (m t : ℝ) (hm : collision K c b σ s a j m)
    (ht : collision K c b σ s a j t) : |m-t| ≤ 4*s^4 := by
  obtain ⟨hd,hk,hv,hr⟩ := hm
  obtain ⟨_,_,hw,he⟩ := ht
  have hh := spread hb hd hv hw c σ
  have hl : 1 ≤ (j.2.2.val:ℝ) := by exact_mod_cast (show 1 ≤ j.2.2.val from hk)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have hu := dist_triangle_left (frame c b σ (axisCenter j.2.1) (j.2.2.val*m))
    (frame c b σ (axisCenter j.2.1) (j.2.2.val*t)) (old s a K j.1)
  exact (le_mul_of_one_le_left (abs_nonneg _) hl).trans (hh.trans (by linarith only [hr,he,hu]))

theorem clear (hb : 0 < b) (hl : b < 2) (hs : 0 < s) (ha : s ≤ a) (hm : s ≤ m)
    (h : ∀ j, ¬collision K c b σ s a j m) :
    ∀ i ∈ source K a, ∀ j ∈ drawn c b σ m, s^4 ≤ dist i j := by
  rintro i hi _ ⟨d,hd,k,hk,hv,rfl⟩
  have hi' : ∃ l, old s a K l = i := by
    rcases hi with hi|⟨e,he,n,_,hw,rfl⟩
    · exact ⟨.inl ⟨i,hi⟩,rfl⟩
    obtain ⟨l,h₁,h₂⟩ := encode hs ha he hw
    exact ⟨.inr l,by simp [old,h₁,h₂,straight]⟩
  obtain ⟨l,rfl⟩ := hi'
  obtain ⟨j,rfl,rfl⟩ := encode hs hm hd (band_range hb hl hv)
  exact le_of_not_gt fun hn => h (l,j) ⟨hd,hk,hv,hn⟩

theorem ready (hb : 0 < b) (hl : b < 2) (hc : ‖c‖ ≤ 2)
    (hs : 0 < s) (hu : 100*s ≤ 1) (hi : s ≤ b/5)
    (ha : a ∈ Icc s (2*s)) (hm : m ∈ Icc s (2*s)) (hk : Spaced K a)
    (hR : 24 ≤ R) (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : ∀ j, ¬collision K c b σ s a j m) : Clearance K c b σ a m s R :=
  ⟨hs,hu,ha,hm,(source_catalog hs ha.1 (by linarith only [hu,ha.2]) hk
    (by linarith only [hR]) hr).joined (catalog hb hl hc hs
      (by linarith only [hu]) hi hm.1 hR σ) (clear hb hl hs ha.1 hm.1 h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end

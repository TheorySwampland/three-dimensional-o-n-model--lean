module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed list of smooth magnetic windows inside the observed shell.
Their heights may be chosen anew at each lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

structure Design (m : ℕ) where
  W : Grid.Window
  k : ℕ
  hk : 4 ≤ (k : ℝ)
  M : ℝ
  hM : 1 ≤ M
  z : Fin m → Site
  center : ∀ i, 5*(M*k) ≤ ‖z i‖ ∧ ‖z i‖ ≤ 50*(M*k)
  color : Fin m → Fin 2

namespace Design

variable {m : ℕ} (d : Design m)

def coeff (ν : Grid.Law) (s : ℕ) (u : Fin m → ℝ) (i : Fin m) (x : Site) : SpinSpace 2 :=
  d.W.weight ν d.k (s/d.M) 1 (u i) (((s/d.M)/d.k) • Grid.embed (d.z i)) none x •
    EuclideanSpace.single (d.color i) 1

theorem center_bounds (s : ℕ) (i : Fin m) :
    5*(s : ℝ) ≤ ‖(((s:ℝ)/d.M)/d.k) • Grid.embed (d.z i)‖ ∧
      ‖(((s:ℝ)/d.M)/d.k) • Grid.embed (d.z i)‖ ≤ 50*s := by
  have hM := zero_lt_one.trans_le d.hM
  have hk : 0 < (d.k : ℝ) := by linarith only [d.hk]
  have h : 0 ≤ (s:ℝ)/d.M/d.k := by positivity
  rw [norm_smul,Real.norm_of_nonneg h,Grid.norm_embed]
  constructor
  · exact (show 5*(s:ℝ) = (s:ℝ)/d.M/d.k*(5*(d.M*d.k)) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (d.center i).1 h)
  · exact (mul_le_mul_of_nonneg_left (d.center i).2 h).trans_eq (by field_simp)

theorem support {ν : Grid.Law} {s : ℕ} {u : Fin m → ℝ} {i : Fin m} {x : Site}
    (hs : 4 ≤ (s:ℝ)/d.M)
    (hx : d.W.weight ν d.k (s/d.M) 1 (u i)
      (((s/d.M)/d.k) • Grid.embed (d.z i)) none x ≠ 0) :
    x ∈ box (60*s) \ box (4*s) := by
  have hℓ := div_le_self (Nat.cast_nonneg s : (0 : ℝ) ≤ s) d.hM
  have ht := d.W.weight_support d.hk hs hx
  obtain ⟨hl,hh⟩ := d.center_bounds s i
  rw [Finset.mem_sdiff,Critical.mem_box_norm,Critical.mem_box_norm,
    ← Grid.norm_embed,not_le]
  push_cast
  let y := (((s:ℝ)/d.M)/d.k) • Grid.embed (d.z i)
  have hu := norm_le_norm_sub_add (Grid.embed x) y
  have hv := norm_le_norm_sub_add y (Grid.embed x)
  rw [norm_sub_rev] at hv
  constructor <;> linarith only [hu,hv,hl,hh,hℓ,ht,hs]

theorem signal (ν : Grid.Law) {s : ℕ} (hs : 4 ≤ (s:ℝ)/d.M)
    (u : Fin m → ℝ) (i : Fin m) (σ : SpinConfiguration 2) :
    d.W.channel ν (2*256*s) d.k (s/d.M) 1 (u i)
        (((s/d.M)/d.k) • Grid.embed (d.z i)) none (d.color i) σ =
      Gap.Report.signal 256 s (d.coeff ν s u) σ i := by
  let w := d.W.weight ν d.k (s/d.M) 1 (u i) (((s/d.M)/d.k) • Grid.embed (d.z i)) none
  symm
  calc
    _ = ∑ x ∈ box (2*256*s) \ box s, w x * (σ x).val (d.color i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change ⟪w x • EuclideanSpace.single (d.color i) (1:ℝ), (σ x).val⟫_ℝ = _
      erw [real_inner_smul_left,EuclideanSpace.inner_single_left,map_one,one_mul]
    _ = ∑ x ∈ box (2*256*s), w x * (σ x).val (d.color i) := by
      refine Finset.sum_subset Finset.sdiff_subset fun x hx hn => ?_
      have h : x ∈ box s := by
        by_contra h
        exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
      apply mul_eq_zero_of_left
      by_contra h'
      exact (Finset.mem_sdiff.mp (d.support (u := u) hs h')).2 (Critical.Cut.box_subset (by omega) h)

end Design

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end

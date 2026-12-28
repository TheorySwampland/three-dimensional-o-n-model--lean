module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Meeting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Buffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The charge for the middle part of the old panel in a finite shell.
The prediction radius is fixed using the smaller of the two radius units.
The point price and the box sum use the same unit throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos boxSum_mono)
open Budget.Buffer (price part)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open White (labels)
open scoped Classical

variable {n B : ℕ} {M δ m E C γ h Z : ℝ} {ν : Channel.State}
    (g : Problem n M δ m B)

theorem margin {x : Site} (hb : 0 < B) (hx : x ∈ g.W) {r : ℕ} (hr : r ≤ B) :
    move x (box (r+1)) ⊆ g.Λ := by
  intro z hz
  have ht := Bridge.in_cube.mp hx
  rw [Λ, Bridge.in_cube]
  refine (dist_triangle z x g.y).trans ((add_le_add (Bridge.in_cube.mp hz) ht).trans ?_)
  exact_mod_cast (show r+1+7*B ≤ 20*B by omega)

theorem size {V : Finset Site} (hb : 0 < B) (hV : V ⊆ g.W) :
    (V.card : ℝ) ≤ (15*B : ℝ)^3 := by
  have ht := card_le_card hV
  rw [W, move, card_map, PhaseDiagram.Pressure.box_card] at ht
  exact_mod_cast ht.trans (Nat.pow_le_pow_left (by omega : 2*(7*B)+1 ≤ 15*B) 3)

private theorem simplify_price {v : ℝ} (a : Bridge.Calibration ν E C γ) (hb : 0 < B)
    (hh : 0 < h) (hz : 0 ≤ Z) (hs : v ≤ (15*B : ℝ)^3)
    {R : ℕ} (hr : R ≤ B) (hl : h * B ≤ R+1) :
    v * (Z / boxSum ν B) * (Fisher.factor E C γ * (1+Z) *
        (boxSum ν R / ((R:ℝ)+1)^3)) ≤
      15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  have hc := Fisher.factor_pos a
  have hx := boxSum_pos a.free B
  have hy := boxSum_pos a.free R
  have ht : 0 < h * B := by positivity
  have hu := div_le_div₀ hx.le (boxSum_mono a.free hr) (pow_pos ht 3)
    (pow_le_pow_left₀ ht.le hl 3)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hs (show 0 ≤ Z / boxSum ν B by positivity))
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Fisher.factor E C γ * (1+Z)))
    (by positivity) (by positivity))
  exact le_of_eq (by field_simp)

theorem buffer (a : Bridge.Calibration ν E C γ) (hb : 0 < B)
    (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z) {V W : Finset Site}
    (Y : Panel) (hy : Y.Fits g.W Z) (hv : V ⊆ g.W) (hw : W ⊆ g.W)
    (hs : ∀ x ∈ W, ∀ y ∈ V, 3*(h*g.R) ≤ dist x y) :
    price g.μ (boxSum ν B) g.W V W Y (h*g.R) ≤
      15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  let R := ⌊h * B⌋₊
  let Q := part Y (Budget.Buffer.side W Y.support (h*g.R))
  let L := part Y (Budget.Buffer.center W Y.support (h*g.R))
  have hr : R ≤ B := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hu)
  have hl : h * B ≤ R+1 := (Nat.lt_floor_add_one _).le
  have hq : Q.support ⊆ Y.support := Budget.Buffer.side_subset
  have hL : L.support ⊆ Y.support := sdiff_subset
  have hL' := hL.trans hy.1
  have hQ' := hq.trans hy.1
  have ht := union_subset hv hw
  have hS : sites (truth (V ∪ W) ∪ Q.read) ⊆ g.W := by
    rw [sites_union, sites_truth, sites_read]
    exact union_subset ht hQ'
  have hd : ∀ j ∈ Bridge.tags Q, j.1 ∈ g.Λ := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact g.contains (hQ' hx)
  have hZ : Bridge.Limited (Bridge.tags Q) Z :=
    Bridge.tags_limited hz (show Q.Fits g.W Z from ⟨hQ',fun i hi => hy.2 i (hq hi)⟩)
  have hsep : ∀ x ∈ L.support, Disjoint (V ∪ W) (move x (box R)) := by
    intro x hx
    refine disjoint_left.mpr fun y hy hm => ?_
    have he := Budget.Buffer.center_away hs x hx y hy
    have hi := Bridge.in_cube.mp hm
    rw [dist_comm] at hi
    exact he.not_ge (hi.trans ((Nat.floor_le (by positivity : 0 ≤ h * B)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g.unit_le) hh.le)))
  have he : truth (V ∪ W) ∪ Q.read ∪ ∅ = labels (V ∪ W) (Bridge.tags Q) := by
    rw [union_empty, labels, Bridge.tags_read]
  have h₁ : sites L.read ⊆ g.W := by rw [sites_read]; exact hL'
  have h₂ : sites ∅ ⊆ g.W := by simp [sites]
  change cmi (H g.μ (boxSum ν B) g.W) (truth (V ∪ W) ∪ Q.read) ∅ L.read ≤ _
  rw [cmi_eq _ _ hS h₂ h₁]
  refine le_trans ?_ (simplify_price a hb hh hz (g.size hb hL') hr hl)
  exact Fisher.finite a g.σ L (boxSum_pos a.free _) hz hz
    (div_le_div_of_nonneg_left hz (boxSum_pos a.free _) (boxSum_mono a.free hr))
    hd ⟨hL'.trans g.contains, fun x hx => hy.2 x (hL hx)⟩ hZ
    (Bridge.tags_apart disjoint_sdiff) (ht.trans g.contains) he
    (fun _ hx => g.margin hb (hL' hx) hr) hsep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end

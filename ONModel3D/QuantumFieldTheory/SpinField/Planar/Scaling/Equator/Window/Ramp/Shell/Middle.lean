module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Buffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimate the exceptional-event cost of the part of the old
panel separated from both sets of true spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos boxSum_mono)
open Budget.Buffer (part)
open Budget.Centered (middle logDensity)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open White (labels)
open scoped Classical

variable {n B : ℕ} {M δ m E C γ h Z : ℝ} {ν : Channel.State}
    (g : Problem n M δ m B)

theorem middle_event (a : Bridge.Calibration ν E C γ) (hb : 0 < B)
    (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z) {V W : Finset Site}
    (Y : Panel) (hy : Y.Fits g.W Z) (hv : V ⊆ g.W) (hw : W ⊆ g.W)
    (hs : ∀ x ∈ W, ∀ y ∈ V, 3*(h*g.R) ≤ dist x y) (e : Set White.Sample) :
    (∫ p in e, max (middle g.μ (boxSum ν B) g.W V W Y (h*g.R) p) 0
      ∂White.law g.μ (boxSum ν B)) ≤
      (3 + 4 * (15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3)) *
        Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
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
  have hd : ∀ j ∈ Bridge.tags Q, j.1 ∈ g.W := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hQ' hx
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
  have htags : Bridge.tags Y = Bridge.tags Q ∪ Bridge.tags L := by
    unfold Bridge.tags
    change _ = (Budget.Buffer.side W Y.support (h*g.R)).image (fun x => (x,Y.weight x)) ∪
      (Y.support \ Budget.Buffer.side W Y.support (h*g.R)).image (fun x => (x,Y.weight x))
    rw [← image_union, union_sdiff_of_subset Budget.Buffer.side_subset]
  have hi := Fisher.panel_event g.σ a L (boxSum_pos a.free B) hz hz
    (div_le_div_of_nonneg_left hz (boxSum_pos a.free _) (boxSum_mono a.free hr))
    (g.resamples hb) g.contains ht hd
    ⟨hL',fun x hx => hy.2 x (hL hx)⟩ hZ (Bridge.tags_apart disjoint_sdiff)
    (fun _ hx => g.margin hb (hL' hx) hr) hsep e
  rw [← htags] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4))) (Real.sqrt_nonneg _))
  exact simplify_price a hb hh hz (g.size hb hL') hr hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end

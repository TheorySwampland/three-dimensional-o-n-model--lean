module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Design

/-! A priori cost of true candidate sites given the actual old white
panel, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Problem

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

variable {n p l B : ℕ} {D M δ m E C γ h Z θ N : ℝ} {ν : Channel.State}
    {d : Rate} (g : Problem n M δ m B)

variable [Coupling β] in
theorem cost (a : Bridge.Calibration β ν E C γ) (hc : Budget.FiniteCover β D p)
    (hb : 0 < B) (hmass : (B:ℝ) * Thermal.m β ≤ 1) (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z)
    {P W : Finset Site} (Y : Panel) (hy : Y.Fits g.W Z) (hp : P ⊆ g.W)
    (hw : W ⊆ move g.y (box (2*g.R)))
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ P, 3*(h*g.R) ≤ dist x y) :
    cmi (H (Problem.μ β g) (NonGaussian.boxSum ν B) g.W) (truth P) (truth g.J ∪ Y.read) (truth W) ≤
      D * (1/h)^p + 15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  have ha := union_subset g.jin hp
  have ht := hw.trans g.core
  exact (Budget.Buffer.finite g.σ _ Y hc (hb.trans_le g.unit_le) hh hu
    ((Problem.in_region g) hb) (g.neighbors hb) hs ha ht hy.1 hw).trans
    (add_le_add le_rfl ((Problem.buffer g) a hb hmass hh hu hz Y hy ha ht hs))

private theorem scale_price (a : Bridge.Calibration β ν E C γ) (hd : 0 ≤ D) (hn : 1 ≤ N)
    (hz : 1 ≤ Z) (hp : Z^d.p ≤ N)
    (hh : 0 < h) (hu : h ≤ 1) (hi : 1/h ≤ N^θ)
    (ht : θ * ((p:ℝ) + 3) + 2 / d.p ≤ d.α)
    (hc : constant D E C γ ≤ d.C) :
    D * (1/h)^p + 15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 ≤
      d.C * N^d.α := by
  have hf := Fisher.factor_pos a
  have hn' := zero_lt_one.trans_le hn
  have hz' := zero_lt_one.trans_le hz
  have hg : 1 ≤ 1/h := (one_le_div hh).mpr hu
  have hb : 1 ≤ (1/h)^3 := one_le_pow₀ hg
  have hr : 1 ≤ (1/h)^p := one_le_pow₀ hg
  have hk := one_le_pow₀ (n := 2) hz
  let t := (1/h)^(p+3) * Z^2
  have he : 0 < (d.p:ℝ) := by exact_mod_cast (show 0 < d.p by have := d.degree; omega)
  have hx : Z^2 ≤ N ^ (2 / (d.p:ℝ)) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ 2 / (d.p:ℝ)))
    rw [← Real.rpow_natCast_mul hz'.le, mul_div_cancel₀ _ he.ne', Real.rpow_two]
  have ht' : t ≤ N^d.α := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi (p+3)) hx
      (sq_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_add hn']
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    exact ht
  refine le_trans ?_ (mul_le_mul hc ht' (by unfold t; positivity) (zero_le_one.trans d.constant))
  rw [constant, add_mul]
  have h₁ : (1/h)^p ≤ t := by
    unfold t
    rw [pow_add]
    exact (le_mul_of_one_le_right (by positivity) hb).trans (le_mul_of_one_le_right (by positivity) hk)
  have h₂ : (1/h)^3 * Z^2 ≤ t := by
    unfold t
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hr) (sq_nonneg _)
  refine add_le_add (mul_le_mul_of_nonneg_left h₁ hd) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  calc
    _ ≤ 15^3 * Fisher.factor E C γ * Z * (2*Z) * (1/h)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    _ = _ := by ring

variable [Coupling β] in
theorem auxiliary_price (a : Bridge.Calibration β ν E C γ) (hc : Budget.FiniteCover β D p)
    (hd : 0 ≤ D) (hc' : constant D E C γ ≤ d.C)
    (hb : 0 < B) (hmass : (B:ℝ) * Thermal.m β ≤ 1) (h₀ : Range d l M δ m)
    (k : ℕ) {u : Fin n → ℝ} (hv : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (G : Gap g.y g.R ∅)
    (hp : (M*m^3)^d.p ≤ N) {W : Finset Site} (hw : W ⊆ G.middle)
    (hh : 0 < h) (hu : h ≤ 1) (hi : 1/h ≤ N^θ)
    (ht : θ * ((p:ℝ) + 3) + 2 / d.p ≤ d.α)
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ G.P, 3*(h*g.R) ≤ dist x y) :
    Auxiliary.price (Problem.μ β g) (NonGaussian.boxSum ν B) g.W (g.seen k u) G W ≤ d.C * N^d.α := by
  classical
  have hZ := h₀.one.trans h₀.base
  have hY : (g.panel k u).Fits g.W (M*m^3) := by
    refine ⟨(filter_subset _ _).trans g.sin, fun i hi => ?_⟩
    have hx := g.motion.bound u hv i (mem_filter.mp hi).1
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left g.upper (zero_le_one.trans h₀.fixed))⟩
  exact ((Problem.cost g) a hc hb hmass hh hu (zero_le_one.trans hZ) _ hY (g.gap_inside G)
    (hw.trans (G.middle_band.trans (Bridge.band_cover G))) hs).trans
      (scale_price a hd (hZ.trans (h₀.lower.trans hp)) hZ hp hh hu hi ht hc')

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono)
open Budget.Buffer (part)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open White (labels)
open scoped Classical

variable {n B : ℕ} {M δ m E C γ h Z : ℝ} {ν : Channel.State}
    (g : Problem n M δ m B)

variable [Coupling β] in
theorem middle_event (a : Bridge.Calibration β ν E C γ) (hb : 0 < B) (hmass : (B:ℝ) * Thermal.m β ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z) {V W : Finset Site}
    (Y : Panel) (hy : Y.Fits g.W Z) (hv : V ⊆ g.W) (hw : W ⊆ g.W)
    (hs : ∀ x ∈ W, ∀ y ∈ V, 3*(h*g.R) ≤ dist x y) (e : Set White.Sample) :
    (∫ p in e, max (Budget.Centered.middle β (Problem.μ β g) (NonGaussian.boxSum ν B) g.W V W Y (h*g.R) p) 0
      ∂White.law (Problem.μ β g) (NonGaussian.boxSum ν B)) ≤
      (3 + 4 * (15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3)) *
        Real.sqrt ((White.law (Problem.μ β g) (NonGaussian.boxSum ν B)).real e) := by
  let R := ⌊h * B⌋₊
  let Q := Budget.Buffer.part Y (Budget.Buffer.side W Y.support (h*g.R))
  let L := Budget.Buffer.part Y (Budget.Buffer.center W Y.support (h*g.R))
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
  have hi := Fisher.panel_event g.σ a L (Row.boxSum_pos a.free B) hz hz
    (div_le_div_of_nonneg_left hz (Row.boxSum_pos a.free _) (Row.boxSum_mono a.free hr))
    (Length.window_mono (Length.in_band a.free.band) hr hmass)
    ((Problem.resamples g) hb) g.contains ht hd
    ⟨hL',fun x hx => hy.2 x (hL hx)⟩ hZ (Bridge.tags_apart disjoint_sdiff)
    (fun _ hx => g.margin hb (hL' hx) hr) hsep e
  rw [← htags] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4))) (Real.sqrt_nonneg _))
  exact simplify_price a hb hh hz (g.size hb hL') hr hl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Problem
end

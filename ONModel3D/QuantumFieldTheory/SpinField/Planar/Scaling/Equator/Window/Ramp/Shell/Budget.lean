module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Buffer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A priori cost of true candidate sites given the actual old white
panel. The radius and time exponents here are independent of the
number of shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

variable {n p l B : ℕ} {D M δ m E C γ h Z θ N : ℝ} {ν : Channel.State}
    {d : Rate} (g : Problem n M δ m B)

theorem neighbors (hb : 0 < B) : neighborhood g.W ⊆ g.Λ :=
  (neighbor_ball g.y (7*B)).trans (map_subset_map.mpr
    ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega)))

theorem cost (a : Bridge.Calibration ν E C γ) (hc : Budget.FiniteCover D p)
    (hb : 0 < B) (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z)
    {P W : Finset Site} (Y : Panel) (hy : Y.Fits g.W Z) (hp : P ⊆ g.W)
    (hw : W ⊆ move g.y (box (2*g.R)))
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ P, 3*(h*g.R) ≤ dist x y) :
    cmi (H g.μ (boxSum ν B) g.W) (truth P) (truth g.J ∪ Y.read) (truth W) ≤
      D * (1/h)^p + 15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3 := by
  have ha := union_subset g.jin hp
  have ht := hw.trans g.core
  exact (Budget.Buffer.finite g.σ _ Y hc (hb.trans_le g.unit_le) hh hu
    (g.in_region hb) (g.neighbors hb) hs ha ht hy.1 hw).trans
    (add_le_add le_rfl (g.buffer a hb hh hu hz Y hy ha ht hs))

def constant (D E C γ : ℝ) := D + 2 * 15^3 * Fisher.factor E C γ

private theorem scale_price (a : Bridge.Calibration ν E C γ) (hd : 0 ≤ D) (hn : 1 ≤ N)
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

theorem gap_inside (G : Gap g.y g.R ∅) : G.P ⊆ g.W := by
  have he : ball g.y g.R 2 = move g.y (box (2*g.R)) := by
    have h : ⌊(2:ℝ)*g.R⌋₊ = 2*g.R := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2*g.R)
    rw [ball,h]
  exact G.inside.trans ((ball_mono (G.lt.le.trans G.two)).trans (by rw [he]; exact g.core))

theorem auxiliary_price (a : Bridge.Calibration ν E C γ) (hc : Budget.FiniteCover D p)
    (hd : 0 ≤ D) (hc' : constant D E C γ ≤ d.C)
    (hb : 0 < B) (h₀ : Range d l M δ m)
    (k : ℕ) {u : Fin n → ℝ} (hv : u ∈ cube (Fin n)) (G : Gap g.y g.R ∅)
    (hp : (M*m^3)^d.p ≤ N) {W : Finset Site} (hw : W ⊆ G.middle)
    (hh : 0 < h) (hu : h ≤ 1) (hi : 1/h ≤ N^θ)
    (ht : θ * ((p:ℝ) + 3) + 2 / d.p ≤ d.α)
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ G.P, 3*(h*g.R) ≤ dist x y) :
    Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G W ≤ d.C * N^d.α := by
  classical
  have hZ := h₀.one.trans h₀.base
  have hY : (g.panel k u).Fits g.W (M*m^3) := by
    refine ⟨(filter_subset _ _).trans g.sin, fun i hi => ?_⟩
    have hx := g.motion.bound u hv i (mem_filter.mp hi).1
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left g.upper (zero_le_one.trans h₀.fixed))⟩
  exact (g.cost a hc hb hh hu (zero_le_one.trans hZ) _ hY (g.gap_inside G)
    (hw.trans (G.middle_band.trans (Bridge.band_cover G))) hs).trans
      (scale_price a hd (hZ.trans (h₀.lower.trans hp)) hZ hp hh hu hi ht hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end

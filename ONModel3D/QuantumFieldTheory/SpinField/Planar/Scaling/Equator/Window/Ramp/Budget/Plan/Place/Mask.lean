module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discard the old Gaussian readings on the trial region for the
initial event test. The same clearance works for every shell index,
including a fully revealed old panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)

theorem mask_fits {Y : Panel} {V W : Finset Site} {Z : ℝ} (hy : Y.Fits V Z) :
    (mask Y W).Fits V Z :=
  ⟨sdiff_subset.trans hy.1,fun x hx => hy.2 x (mem_sdiff.mp hx).1⟩

namespace Grid

variable {ν : State} {n B l : ℕ} {M δ m N D E C γ : ℝ} {d : Rate}
    (g : Problem n M δ m B) (t : Grid ν g.R N) (G : Gap g.y g.R ∅)
    (k : ℕ) {u : Fin n → ℝ}

theorem old_fits (h₀ : Range d l M δ m) (hu : u ∈ cube (Fin n)) :
    (g.panel k u).Fits g.W (M * m^3) := by
  classical
  refine ⟨(filter_subset _ _).trans g.sin,fun x hx => ?_⟩
  have he := g.motion.bound u hu x (mem_filter.mp hx).1
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left g.upper (zero_le_one.trans h₀.fixed))⟩

private theorem masked_power (a : Bridge.Calibration ν E C γ) (hd : 0 ≤ D)
    {Z h : ℝ} (hh : 0 < h) (hz : 0 ≤ Z) (hz' : Z ≤ N) (hi : 1/h ≤ N)
    (hn : 343 ≤ N) (hN : Problem.constant D E C γ ≤ N) :
    4 * Problem.fee D E C γ Z h 3 + 15 ≤ N^10 := by
  have ht : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le ht
  have hf := Shell.Fisher.factor_pos a
  have he : Problem.fee D E C γ Z h 3 ≤ N^6 := by
    have hm := pow_le_pow_left₀ (by positivity) hi 3
    unfold Problem.fee
    calc
      _ ≤ D * N^3 + 15^3 * Shell.Fisher.factor E C γ * N * (2*N) * N^3 := by
        refine add_le_add (mul_le_mul_of_nonneg_left hm hd)
          (mul_le_mul ?_ hm (by positivity) (by positivity))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hz' (by positivity))
          (by linarith only [ht,hz']) (by positivity) (by positivity)
      _ ≤ D * N^5 + 15^3 * Shell.Fisher.factor E C γ * N * (2*N) * N^3 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num)) hd) le_rfl
      _ = Problem.constant D E C γ * N^5 := by unfold Problem.constant; ring
      _ ≤ N * N^5 := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = N^6 := by ring
  have hm : 343 * N^6 ≤ N^10 := by
    refine (mul_le_mul_of_nonneg_right (hn.trans
      (le_self_pow₀ ht (by norm_num : (4:ℕ) ≠ 0))) (by positivity : 0 ≤ N^6)).trans_eq ?_
    ring
  linarith only [he,hm,one_le_pow₀ (n := 6) ht]

theorem masked_event (a : Bridge.Calibration ν E C γ) (hc : FiniteCover D 3)
    (hd : 0 ≤ D) (hb : 0 < B) (h₀ : Range d l M δ m) (hu : u ∈ cube (Fin n))
    (hp : (M*m^3)^d.p ≤ N) (hn : 343 ≤ N) (hN : Problem.constant D E C γ ≤ N)
    (e : Set White.Sample) :
    (∫ q in e, max (Centered.increment g.μ (boxSum ν B) g.W g.J G.P (t.W G g.J)
        (mask (g.panel k u) (t.W G g.J)) q) 0 ∂White.law g.μ (boxSum ν B)) ≤
      N^10 * Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
  obtain ⟨hh,hl,hi,_⟩ := t.size.clearance
  have hz : 0 ≤ M * m^3 := zero_le_one.trans (h₀.one.trans h₀.base)
  have hw : t.W G g.J ⊆ move g.y (box (2*g.R)) :=
    Geometry.region_middle.trans (G.middle_band.trans (Bridge.band_cover G))
  have hs (x) (hx : x ∈ t.W G g.J) (y) (hy : y ∈ g.J ∪ G.P) :
      3 * (N^(-(4*t.β)) * g.R) ≤ dist x y :=
    (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  refine (g.cost_event a hc hd hb hh hl hz _ (mask_fits (old_fits g k h₀ hu))
    (g.gap_inside G) hw hs e).trans (mul_le_mul_of_nonneg_right
      (masked_power a hd hh hz (h₀.lower.trans hp) (hi.trans ?_) hn hN) (Real.sqrt_nonneg _))
  exact Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small])

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

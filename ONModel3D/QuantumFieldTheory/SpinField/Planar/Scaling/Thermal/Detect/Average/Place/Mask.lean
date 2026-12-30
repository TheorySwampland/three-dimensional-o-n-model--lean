module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discard the old Gaussian readings on the trial region for the
initial event test, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)

namespace Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {ν : State} {n B l : ℕ} {M δ m N D E C γ : ℝ} {d : Rate}
    (g : Problem n M δ m B) (t : Grid β ν g.R N) (G : Gap g.y g.R ∅)
    (k : ℕ) {u : Fin n → ℝ}

private theorem masked_power (a : Bridge.Calibration β ν E C γ) (hd : 0 ≤ D)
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

variable [Coupling β] in
theorem masked_event (a : Bridge.Calibration β ν E C γ) (hc : FiniteCover β D 3)
    (hd : 0 ≤ D) (hb : 0 < B) (hmass : (g.R:ℝ) * Thermal.m β ≤ 1)
    (h₀ : Range d l M δ m) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n))
    (hp : (M*m^3)^d.p ≤ N) (hn : 343 ≤ N) (hN : Problem.constant D E C γ ≤ N)
    (e : Set White.Sample) :
    (∫ q in e, max (Centered.increment β (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W g.J G.P (t.W G g.J)
        (mask (g.panel k u) (t.W G g.J)) q) 0 ∂White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)) ≤
      N^10 * Real.sqrt ((White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)).real e) := by
  obtain ⟨hh,hl,hi,_⟩ := t.size.clearance
  have hz : 0 ≤ M * m^3 := zero_le_one.trans (h₀.one.trans h₀.base)
  have hw : t.W G g.J ⊆ move g.y (box (2*g.R)) :=
    Geometry.region_middle.trans (G.middle_band.trans (Bridge.band_cover G))
  have hs (x) (hx : x ∈ t.W G g.J) (y) (hy : y ∈ g.J ∪ G.P) :
      3 * (N^(-(4*t.β)) * g.R) ≤ dist x y :=
    (t.distance G x hx y hy).trans_eq (dist_eq_norm x y).symm
  refine ((Shell.Problem.cost_event g) a hc hd hb
    (Length.window_mono (Length.in_band a.free.band) g.unit_le hmass) hh hl hz _ (mask_fits (old_fits g k h₀ hu))
    (g.gap_inside G) hw hs e).trans (mul_le_mul_of_nonneg_right
      (masked_power a hd hh hz (h₀.lower.trans hp) (hi.trans ?_) hn hN) (Real.sqrt_nonneg _))
  exact Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small])

end Grid

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {R : ℕ} {N : ℝ}

theorem tight_fits (t : Grid β ν R N) (W : Finset Site) {s Z : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hz : 2 * precision t.α ν R t.r ≤ Z) :
    (t.panel W s).Fits W Z := by
  have hp := Scale.precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  refine ⟨Subset.refl _,fun _ _ => ⟨mul_nonneg (add_nonneg zero_le_one hs.1) hp.le,?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hs.2] : 1+s ≤ 2) hp.le).trans hz

variable {n B l : ℕ} {M δ m D E C γ : ℝ} {d : Rate} (g : Problem n M δ m B)
    (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) {u : Fin n → ℝ}

variable [Coupling β] in
theorem masked_cost (a : Bridge.Calibration β ν E C γ) (hc : FiniteCover β D 3)
    (hd : 0 ≤ D) (hb : 0 < B) (hmass : (g.R:ℝ) * Thermal.m β ≤ 1)
    (h₀ : Range d l M δ m) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n))
    (hp : (M*m^3)^d.p ≤ N) (hκ : 1/(d.p:ℝ) ≤ epsilon t.α)
    (hn : 343 ≤ N) (hN : Problem.constant D E C γ ≤ N) :
    ∃ Z : ℝ, 0 ≤ Z ∧ (g.panel k u).Fits g.W Z ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel (t.W G g.J) s).Fits (t.W G g.J) Z) ∧
      2 * Z / NonGaussian.boxSum ν B ≤ 16 * Critical.slidingConstant * whitePrice ν t.α g.R t.r ∧
      ∀ e : Set White.Sample,
        (∫ q in e, max (Centered.increment β (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W g.J G.P (t.W G g.J)
          (mask (g.panel k u) (t.W G g.J)) q) 0 ∂White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)) ≤
            N^10 * Real.sqrt ((White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν B)).real e) := by
  let Z := max (M*m^3) (2 * precision t.α ν g.R t.r)
  have hz : 0 ≤ M * m^3 := zero_le_one.trans (h₀.one.trans h₀.base)
  have hy := old_fits g k h₀ hu
  refine ⟨Z,hz.trans (le_max_left _ _),⟨hy.1,fun x hx =>
    ⟨(hy.2 x hx).1,(hy.2 x hx).2.trans (le_max_left _ _)⟩⟩,
    fun _ hs => t.tight_fits _ hs (le_max_right _ _),?_,
    t.masked_event g G k a hc hd hb hmass h₀ hu hp hn hN⟩
  have hν := t.resolution.growth.free
  have hx := hν.boxSum_pos B
  have he := (Shell.Problem.scale g) hν hb
  have h₁ := t.precision_power he (one_le_two.trans d.degree) hκ hz hp
  have h₂ := t.precision_bound he
  have h₃ : Z / NonGaussian.boxSum ν B ≤ 8 * Critical.slidingConstant * whitePrice ν t.α g.R t.r := by
    have hw := Scale.density_pos hν t.α t.resolution.inner t.outer
    rw [div_le_iff₀ hx]
    refine max_le ((div_le_iff₀ hx).mp ?_) ((div_le_iff₀ hx).mp ?_)
    · exact h₁.trans (mul_le_mul_of_nonneg_right
        (by linarith only [Critical.slidingConstant_pos]) hw.le)
    · rw [mul_div_assoc]
      linarith only [h₂]
  rw [mul_div_assoc]
  linarith only [h₃]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Calibration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Budget
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform event costs with the true pins and the old panel
present. Both the auxiliary gaps and the variable shell use the
same cubic cut and the same prediction calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open Budget.Centered (increment)
open scoped Classical

variable {n p l B : ℕ} {D M δ m E C γ h Z θ N : ℝ} {ν : Channel.State}
    {d : Rate} (g : Problem n M δ m B)

def fee (D E C γ Z h : ℝ) (p : ℕ) :=
  D * (1/h)^p + 15^3 * Fisher.factor E C γ * Z * (1+Z) * (1/h)^3

theorem cost_event (a : Bridge.Calibration ν E C γ) (hc : Budget.FiniteCover D p)
    (hd : 0 ≤ D) (hb : 0 < B) (hh : 0 < h) (hu : h ≤ 1) (hz : 0 ≤ Z)
    {P W : Finset Site} (Y : Panel) (hy : Y.Fits g.W Z) (hp : P ⊆ g.W)
    (hw : W ⊆ move g.y (box (2*g.R)))
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ P, 3*(h*g.R) ≤ dist x y) (e : Set White.Sample) :
    (∫ q in e, max (increment g.μ (boxSum ν B) g.W g.J P W Y q) 0
      ∂White.law g.μ (boxSum ν B)) ≤
      (4 * fee D E C γ Z h p + 15) * Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
  have hr := hb.trans_le g.unit_le
  have hl : 0 < h * g.R := mul_pos hh (Nat.cast_pos.mpr hr)
  have h₁ : Budget.Buffer.outside (g.J ∪ P) W Y.support (h*g.R) ⊆ g.W :=
    union_subset (union_subset g.jin hp) ((filter_subset _ _).trans hy.1)
  have h₂ : Budget.Buffer.inside W Y.support (h*g.R) ⊆ g.W :=
    union_subset (hw.trans g.core) ((filter_subset _ _).trans hy.1)
  obtain ⟨s⟩ := hc g.R hr g.y _ _ g.Λ g.σ h hh hu
    (Budget.Buffer.local_cube hl.le
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hw)
    (fun x hx y hy => (Budget.Buffer.remain hl.le hs x hx y hy).trans_eq (dist_eq_norm x y))
    ((Layer.Ramp.neighbors (union_subset h₁ h₂)).trans (g.neighbors hb))
  have ha := union_subset g.jin hp
  have ht := hw.trans g.core
  refine (Budget.Centered.event (g.in_region hb) (boxSum ν B) Y hl hs ha ht hy.1 s
    (by positivity) (g.middle_event a hb hh hu hz Y hy ha ht hs) e).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold fee
  linarith only [show 0 ≤ D * (1/h)^p by positivity]

/-- One constant works for every shell count, window and panel,
including the regimes in which the prediction radius rounds to zero. -/
theorem cost_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B), 0 < B →
      ∀ {h Z : ℝ}, 0 < h → h ≤ 1 → 0 ≤ Z → ∀ {P W : Finset Site} (Y : Panel),
      Y.Fits g.W Z → P ⊆ g.W → W ⊆ move g.y (box (2*g.R)) →
      (∀ x ∈ W, ∀ y ∈ g.J ∪ P, 3*(h*g.R) ≤ dist x y) →
      cmi (H g.μ (boxSum ν B) g.W) (truth P) (truth g.J ∪ Y.read) (truth W) ≤
        K * (1+Z)^2 * (1/h)^3 ∧
      ∀ e : Set White.Sample, (∫ q in e, max (increment g.μ (boxSum ν B) g.W g.J P W Y q) 0
        ∂White.law g.μ (boxSum ν B)) ≤
        K * (1+Z)^2 * (1/h)^3 * Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
  obtain ⟨D,hd,hc⟩ := Budget.finiteCover_of_twist ht
  obtain ⟨E,C,γ,a⟩ := Bridge.calibration_of_twist hν ht
  have hf := Fisher.factor_pos a
  let F := D + 15^3 * Fisher.factor E C γ
  have hF : 0 < F := by unfold F; positivity
  refine ⟨4*F+15, by positivity, ?_⟩
  intro n B M δ m g hb h Z hh hu hz P W Y hy hp hw hs
  have h₁ : 1 ≤ (1+Z)^2 := one_le_pow₀ (le_add_of_nonneg_right hz)
  have h₂ : 1 ≤ (1/h)^3 := one_le_pow₀ ((one_le_div hh).mpr hu)
  have h₃ := one_le_mul_of_one_le_of_one_le h₁ h₂
  have h₄ : fee D E C γ Z h 3 ≤ F * (1+Z)^2 * (1/h)^3 := by
    unfold fee F
    rw [add_mul,add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hd.le h₁) (by positivity)) (mul_le_mul_of_nonneg_right ?_
        (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hz]) (by positivity)
  have h₅ : 0 ≤ F * (1+Z)^2 * (1/h)^3 := by positivity
  constructor
  · refine (g.cost a hc hb hh hu hz Y hy hp hw hs).trans (h₄.trans ?_)
    linarith only [h₃,h₅]
  intro e
  refine (g.cost_event a hc hd.le hb hh hu hz Y hy hp hw hs e).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  linarith only [h₃,h₄]

theorem auxiliary_event (a : Bridge.Calibration ν E C γ) (hc : Budget.FiniteCover D p)
    (hd : 0 ≤ D) (hc' : constant D E C γ ≤ d.C)
    (hb : 0 < B) (h₀ : Range d l M δ m)
    (k : ℕ) {u : Fin n → ℝ} (hv : u ∈ cube (Fin n)) (G : Gap g.y g.R ∅)
    (hp : (M*m^3)^d.p ≤ N) {W : Finset Site} (hw : W ⊆ G.middle)
    (hh : 0 < h) (hu : h ≤ 1) (hi : 1/h ≤ N^θ)
    (ht : θ * ((p:ℝ) + 3) + 2 / d.p ≤ d.α)
    (hs : ∀ x ∈ W, ∀ y ∈ g.J ∪ G.P, 3*(h*g.R) ≤ dist x y)
    (e : Set White.Sample) :
    (∫ q in e, max (increment g.μ (boxSum ν B) g.W g.J G.P W (g.panel k u) q) 0
      ∂White.law g.μ (boxSum ν B)) ≤
      (4 * (d.C * N^d.α) + 15) * Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
  have hZ := h₀.one.trans h₀.base
  have hY : (g.panel k u).Fits g.W (M*m^3) := by
    refine ⟨(filter_subset _ _).trans g.sin, fun i hi => ?_⟩
    have hx := g.motion.bound u hv i (mem_filter.mp hi).1
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left g.upper (zero_le_one.trans h₀.fixed))⟩
  refine (g.cost_event a hc hd hb hh hu (zero_le_one.trans hZ) _ hY (g.gap_inside G)
    (hw.trans (G.middle_band.trans (Bridge.band_cover G))) hs e).trans ?_
  refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
    (by norm_num : (0:ℝ) ≤ 4)) le_rfl) (Real.sqrt_nonneg _)
  exact scale_price a hd (hZ.trans (h₀.lower.trans hp)) hZ hp hh hu hi ht hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end

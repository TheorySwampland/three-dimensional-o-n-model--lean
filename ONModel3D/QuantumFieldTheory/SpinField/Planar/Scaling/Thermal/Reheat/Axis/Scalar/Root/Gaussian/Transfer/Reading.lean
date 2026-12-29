module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Site
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate

/-! Feed the absolute conditional mean of an actual bounded local
reading into the spatial moment estimate. The first test uses
only finite free boxes and the same temperature as the full law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Infrared.Panel.White
open Tower (Cost First Local)
open Tower.Scale (decay decay_ratio)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r R n : ℕ} {p q K : ℝ}

open Contact (project transport project_continuous)
open Equator.Window.Ramp.Budget.Trial.Relay (update_on_boundary)

variable {W : Ω → ℝ}

def score (b : Length.Band) (r : ℕ) (W : Ω → ℝ) : Cost := by
  classical
  exact fun D C σ => if Box r C then |project b D (transport (center r C) W) σ| else 0

theorem score_box (b : Length.Band) (r : ℕ) (W : Ω → ℝ) (D : Finset Site) (x : Site)
    (σ : Ω) :
    score b r W D (move x (box r)) σ = |project b D (transport x W) σ| := by
  rw [score,ite_eq_left (show Box r (move x (box r)) from ⟨_,rfl⟩),center_box]

theorem score_zero (b : Length.Band) (r : ℕ) (W : Ω → ℝ) (D : Finset Site) (σ : Ω) :
    score b r W D (box r) σ = |project b D W σ| := by
  rw [← Tower.centered r,score_box]
  have he : transport 0 W = W := funext fun τ => congrArg W (funext fun x =>
    congrArg τ (zero_add x))
  rw [he]

theorem score_local (b : Length.Band) (hw : Continuous W)
    (hs : DependsOn W (box r : Set Site)) (hb : ∀ σ, |W σ| ≤ 1) :
    Local b (score b r W) := by
  have hc (x : Site) : Continuous (transport x W) := hw.comp (continuous_shift x)
  constructor
  · intro D C
    unfold score
    by_cases h : Box r C
    · simp only [ite_eq_left h]
      exact (project_continuous _ _ (hc _)).abs
    simp only [ite_eq_right h]
    exact continuous_const
  · intro D C σ
    unfold score
    split
    · exact abs_nonneg _
    exact le_rfl
  · intro D C _ σ
    unfold score
    split
    · rw [← Real.norm_eq_abs,project]
      simpa using (norm_integral_le_of_norm_le_const (μ := (updateLaw b D σ).toMeasure)
        (f := transport (center r C) W) (C := 2)
        (ae_of_all _ fun τ => (Real.norm_eq_abs _).trans_le ((hb _).trans one_le_two)))
    exact zero_le_two
  · intro D C h σ τ he
    by_cases hC : Box r C
    · obtain ⟨x,rfl⟩ := hC
      rw [score_box,score_box]
      refine congrArg (fun y : ℝ => |y|) (update_on_boundary b he (hc x) ?_)
      intro ρ ξ hξ
      exact hs fun y hy => hξ _ (subset_neighborhood D (h ((mem_move x y).mpr hy)))
    simp only [score,ite_eq_right hC]
  · intro D S C h σ
    by_cases hC : Box r C
    · obtain ⟨x,rfl⟩ := hC
      have hi := (hc x).integrable_of_hasCompactSupport
        (μ := (updateLaw b D σ).toMeasure) (.of_compactSpace _)
      simp only [score_box,project]
      rw [(LayerBridge.Exterior.updates_kernel b h σ).integral hi]
      exact abs_integral_le_integral_abs
    simp [score,hC]
  intro x D C σ
  by_cases hC : Box r C
  · have he : transport (x + center r C) W = transport x (transport (center r C) W) := by
      funext τ
      exact congrArg W (Stiffness.Stem.shift_shift x (center r C) τ).symm
    rw [score,ite_eq_left ((box_move r x C).mpr hC),center_move hC,he,
      Contact.project_transport _ x (hc _),score,ite_eq_left hC]
  rw [score,ite_eq_right (mt (box_move r x C).mp hC),score,ite_eq_right hC]

def Wall (b : Length.Band) (W : Ω → ℝ) (p K : ℝ) (r R : ℕ) : Prop :=
  ∀ {n : ℕ} {o x : Site}, 2*r ≤ n → n ≤ R → x ∈ move o (box n) →
    (∫ σ, |project b (move o (box (2*n))) (transport x W) σ|
      ∂(Spatial.reference b n o).toMeasure) ≤ K * ((r:ℝ)/n)^p

theorem Wall.first (hr : 1 ≤ r) (h : Wall b W p K r R) :
    First b (score b r W) (decay p) K r R := by
  intro n o x hn hn' hx
  simp only [score_box,mul_div_assoc,ratio hr (by omega : 1 ≤ n)]
  exact h hn hn' hx

theorem bound (ht : Current.BoundedTwist) (hK : 1 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hd' : δ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {b : Length.Band} {W : Ω → ℝ} {r R : ℕ},
      1 ≤ r → 4*r ≤ R → Continuous W → DependsOn W (box r : Set Site) →
      (∀ σ, |W σ| ≤ 1) → Wall b W (3+7*δ) K r R →
      (∫ σ, (project b (box R) W σ)^2 ∂(XY.freeState b).toMeasure) ≤
        (B * ((r:ℝ)/R)^(3+δ))^2 := by
  obtain ⟨B,hB,hh⟩ := strict ht hK hd hd'
  refine ⟨B,hB,?_⟩
  intro b W r R hr hR hw hs hb h
  simpa only [score_zero,sq_abs] using hh (score_local b hw hs hb) hr hR (h.first hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer
end

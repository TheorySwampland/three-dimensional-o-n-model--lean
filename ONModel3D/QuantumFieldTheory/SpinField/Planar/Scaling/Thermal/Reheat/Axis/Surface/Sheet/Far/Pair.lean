module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Second
import Mathlib.Tactic.FieldSimp

/-! The cost of one pair of components of the two white panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

variable (l : L.support ⊆ Λ) (u : R.support ⊆ Λ) {K : Type} [Fintype K] (B : Channel ↥Λ K)

theorem pair (a : Detect.Window.Bridge.Calibration β μ D C γ) (s : Scale D C γ N M m)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hmass : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1)
    (hl : L.Fits (move c (box (2*r))) M) (hu : R.Fits (move d (box (2*r))) M)
    (hv₁ : move c (box (4*r)) ⊆ Λ) (hv₂ : move d (box (4*r)) ⊆ Λ)
    (hsep : ∀ x ∈ L.support, ∀ y ∈ R.support, ((r+n:ℕ):ℝ) < dist x y)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / boxSum μ r))
    {h k : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) (hd : 1 ≤ H)
    (i : ↥L.support × Fin 2) (j : ↥R.support × Fin 2) :
    ((panel L (boxSum μ r) l).amp i * (panel R (boxSum μ r) u).amp j)^2 *
      (reports l u B (boxSum μ r) h k).moment (freeGraph a.free.pos.le Λ) (observedSites Λ S)
        i.2 j.2 ⟨i.1.val, l i.1.property⟩ ⟨j.1.val, u j.1.property⟩ 2 ≤
      coefficient C D M m r * risk r S H (fun _ _ => Real.exp (-(n:ℝ)*Thermal.m β)) i.1.val j.1.val := by
  have hx := Row.boxSum_pos a.free r
  have hD := zero_lt_one.trans_le a.one
  have vg := Detect.Window.Prediction.volume a.free D r
  let A := reports l u B (boxSum μ r) h k
  let x : ↥Λ := ⟨i.1.val, l i.1.property⟩
  let y : ↥Λ := ⟨j.1.val, u j.1.property⟩
  have hm := s.price
  have he : ∀ z, A.price z ≤ 6 * M * D^2 / (((r:ℝ)+1)^3 * (D * Equator.Window.Prediction.magnetic μ r)^2) := by
    intro z
    rw [vg,mul_comm (D^2)]
    exact (reports_price l u B hx hm hl hu hv hh hk z).trans_eq
      (mul_div_mul_right _ _ (pow_ne_zero 2 hD.ne')).symm
  have hc := second a s hr hn hmass hv₁ hv₂ A (reports_nonneg l u B _ _ _ hb) hd S he x y
    (hl.1 i.1.property) (hu.1 j.1.property)
    (hsep _ i.1.property _ j.1.property) i.2 j.2
  have hb : ((panel L (boxSum μ r) l).amp i * (panel R (boxSum μ r) u).amp j)^2 ≤
      (M / boxSum μ r)^2 := by
    rw [mul_pow, sq (M / _)]
    exact mul_le_mul (panel_sq L _ l hx hl i) (panel_sq R _ u hx hu j)
      (sq_nonneg _) (div_nonneg hm hx.le)
  have hp : 0 ≤ A.moment (freeGraph a.free.pos.le Λ) (observedSites Λ S) i.2 j.2 x y 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul hb hc hp (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [coefficient,mul_pow D (Equator.Window.Prediction.magnetic μ r),Detect.Window.Prediction.magnetic_sq a.free]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end

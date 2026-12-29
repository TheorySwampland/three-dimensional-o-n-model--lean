module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trial.Rate
import Mathlib.Tactic.Linarith

/-! Compare every bounded decision on the random true records with a
single bounded query of the deterministic Gaussian strip. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trials

open MeasureTheory StatisticalMechanics PhaseDiagram Filter
open Equator.Window.Ramp (Gap)
open Equator.Window.Ramp.Budget
open NonGaussian (boxSum)
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

theorem replace (ht : Current.BoundedTwist) {α : ℝ} (ha : 0 < α)
    {J : ℕ} (hh : 0 < Plan.Scale.step J) (C : ℝ) (a : Plan.Reserve α J)
    (p : ℕ) (hp : 20 ≤ p) :
    ∀ᶠ N : ℝ in atTop, ∀ {b : Length.Band} {R : ℕ} (t : Power.Grid (XY.freeState b) R N),
      t.α = α → t.C = C → t.J = J → (R:ℝ)*m b ≤ 1 →
      ∀ (g : Gap 0 R ∅), 1/g.width ≤ N^t.β → ∀ (P : Finset Site), Disjoint P g.band →
        let ν := XY.freeState b
        Bridge.Replaces ν (boxSum ν R) (Belt.table (N^p) g.band)
          (t.law (t.U g ∅)) (t.A (t.U g ∅)) (((N^(a.γ/8))⁻¹)^2) P := by
  obtain ⟨A,_,hg⟩ := Power.Grid.stopped ht ha hh C
  have hJ : 0 < J := Nat.cast_pos.mp (one_div_pos.mp hh)
  filter_upwards [hg,Pilot.Gaussian.close ht ha hJ p hp,total a A]
    with N h₁ h₂ h₃ b R t hα hC hj hm g hw P hP ν
  obtain ⟨hb,hs⟩ := h₁ t hα hC hj hm
  intro f hf hF q hq hd
  let U := t.U g ∅
  obtain ⟨Q,hQ,hq'⟩ := h₂ t hα hj hm hb g hw P hP f hf hF
  refine ⟨Q,hQ,?_⟩
  have hvalue : (∫ ω, value ν f (q ω) ∂(t.law U).toMeasure) ≤
      ∫ ω, Energy.benefit ν.toMeasure (t.A U ω) f ∂(t.law U).toMeasure := by
    refine integral_mono .of_finite .of_finite fun ω => ?_
    simpa only [value,Energy.utility,sq] using Energy.best ν.toMeasure hf (hq ω) (hd ω)
  have hi := t.inverse_le
  rw [hα] at hi
  rw [hα,hj] at hq'
  refine (hvalue.trans (hs g hw P hP f hf hF)).trans ?_
  unfold Power.Grid.earned
  linarith only [hq',hi,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trials

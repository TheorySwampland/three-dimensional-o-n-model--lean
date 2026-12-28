module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Induct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Control

/-! Passage from the two critical single-probe transfers to genuine
heating. The two-channel prediction estimates are used at criticality,
with all temperatures reached later by the compact table and the
positive-boundary comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Prediction
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {c C W b q Δ : ℝ} {k₀ : ℕ}
  {u : ℕ → ℕ} {Q P : FieldLaw 2}

theorem local_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s) (he : ∀ e ∈ s, e < 11/4)
    (hW : Control ν (11/4) W) (hc : 0 < c)
    (hcost : ∀ᶠ l in atTop, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 0 < C) (hflow : Flow ν k₀ C) (M K : ℕ) (hK : 1 ≤ K) :
    ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop, Local ν (Unit.T ν) M R K k (11/4) H := by
  obtain ⟨k,hk,_,_,H,hH,h⟩ := sharp hν hS hf hs he hW hc hcost hC hflow M K hK
  refine ⟨k,by omega,H*W,mul_nonneg hH (zero_le_one.trans hW.one),?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with R h hR
  exact h.local hν hR (by norm_num) (by omega) hH hW

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s) (he : ∀ e ∈ s, e < 11/4)
    (hb : 0 < b) (haxis : ∀ᶠ j : ℕ in atTop, b * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j))
    (hc : 0 < c)
    (hcost : ∀ᶠ l in atTop, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 0 < C) (hflow : Flow ν k₀ C)
    (hq : 0 ≤ q) (h : HeatedLimit ν S f (Unit.T ν) q u Q P)
    (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S f (Unit.T ν) q (u i) (h.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ B : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < B := by
  obtain ⟨W,hW⟩ := control_of_axis hν hS hf hs he hb haxis
  exact Induction.actual hν hS hf hs he hc hcost
    (Eventually.of_forall fun M =>
      local_bound hν hS hf hs he hW hc hcost hC hflow M 12 (by decide)) hq h hd hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

/-! The homogeneous dose requires just one family of finite-order
prediction estimates at criticality, besides the original geometric
and exponent inputs. The cumulant estimate follows by induction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Prediction
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {s : Set ℝ} {M k : ℕ} {C H q Δ : ℝ}
  {u : ℕ → ℕ} {Q P : FieldLaw 2}

theorem twelve (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hk : 0 < k) (hH : 0 ≤ H)
    (hl : ∀ᶠ R in atTop, Local ν (Unit.T ν) M R 12 k (11/4) H) :
    Twelve ν (Unit.T ν) M := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hc
  obtain ⟨U,_,hu⟩ := single_unit hν hS hp hs he
  refine ⟨?_,k,hk,H,hH,hl⟩
  exact low (U := U) hν (by norm_num) hC (hk.trans_le (le_max_right m k))
    (fun i hi => hm _ ((le_max_left ..).trans hi))
    (hl.mono fun _ h => h.mono (le_max_right ..))
    ((eventually_gt_atTop 0).mono fun _ hr => hu M _ 12 hr) (by decide)

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hC : 0 < C)
    (hc : ∀ᶠ k in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hl : ∀ᶠ M in atTop, ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Local ν (Unit.T ν) M R 12 k (11/4) H)
    (hq : 0 ≤ q) (h : HeatedLimit ν S p (Unit.T ν) q u Q P)
    (hd : Scales Q Δ) (hΔ : Δ < 3/2) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S p (Unit.T ν) q (u i) (h.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ B : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < B := by
  refine Prediction.actual hν hS hp hs he hC hc ?_ hq h hd hΔ
  filter_upwards [hl] with M hM
  obtain ⟨k,hk,H,hH,hL⟩ := hM
  exact twelve hν hS hp hs he hC hc hk hH hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

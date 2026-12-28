module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Axial

/-! Both orientations have vanishing vacuum mean already at any
fixed dyadic separation, before taking an exterior limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation
open Axial (far shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  {K : Family N Axial.width} {m : ℕ} {U : ℕ × ι → Pair} {M B : ℝ}

theorem Readout.mean (h : Readout l N (P.bottom χ) K m U)
    (hn : Tendsto N l atTop) (hd : 0 < P.bottom χ)
    (hk : Preparation P χ l atTop N Axial.width K M)
    (hj : Preparation P ψ l atTop N Axial.width (Axial.conjugate K) B)
    (he : P.bottom ψ = P.bottom χ) :
    Tendsto (fun z => ∫ σ, (U z).X σ ∂vacuum) (atTop.curry l) (𝓝 0) ∧
    Tendsto (fun z => ∫ σ, (U z).Y σ ∂vacuum) (atTop.curry l) (𝓝 0) := by
  have hx := hk.window hn (.of_forall Axial.width_pos)
  have hy := hj.window hn (.of_forall Axial.width_pos)
  rw [he] at hy
  constructor
  · refine nested (g := fun _ => 0) tendsto_const_nhds ?_
    filter_upwards [hx,eventually_curry_iff.mp h] with j hj hj'
    have ht := (SourceMean.window hd hj).const_mul (Axial.width j ^ (-P.bottom χ))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hj'] with i hi
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => (hi.1 σ).symm)
  · refine nested (g := fun _ => 0) tendsto_const_nhds ?_
    filter_upwards [hy,eventually_curry_iff.mp h] with j hj hj'
    have ht := ((SourceMean.window hd hj).const_mul (Axial.width j ^ (-P.bottom χ))).const_mul
      (far m ^ (2*P.bottom χ))
    rw [mul_zero,mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hj'] with i hi
    rw [← Axial.displaced (2^m * N i) (sample (Axial.conjugate K) j i),
      ← integral_const_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [hi.2,Axial.shifted_eq]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end

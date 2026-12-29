module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Calibration
import Mathlib.Tactic.Positivity

/-! The order-twelve estimates for a fixed magnetic insertion use the
physical critical calibration only on the eventual lattice tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ}

theorem actual {k₀ : ℕ} {C : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) (hc : 0 < C)
    (hf : Dose.Transport.Flow ν k₀ C)
    (hu : ∀ i, 0 < u i) (htu : StrictMono u) (M : ℕ) {k : ℕ} {X : Config 2 (k+k)}
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1) :
    Estimate ν S p u hu M X := by
  obtain ⟨d,hd,hd',hsp⟩ := Forest.spaced htu hu hi hx
  obtain ⟨B,hB,hw⟩ := Forest.calibrated hν hS hp hb hc hf (M+1) hd hd'
  obtain ⟨_,A,_,hA,ha⟩ := Equator.Rigid.calibration hν hS hp
  refine ⟨d,hd,hd',2*(1+A)*B,by positivity,?_⟩
  filter_upwards [hsp,ha u hu htu.tendsto_atTop,htu.tendsto_atTop.eventually hw]
    with i hsep hfactor hbound
  refine ⟨hsep,fun n x _ => combine hν (hu i) hsep.1 hA hfactor.2 x (fun c => ?_)⟩
  exact hbound (Sum.elim x (Forest.pinnedSites (u i) (hu i) X)) Forest.isHot (Forest.tone n c)
    (hsep.split x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end

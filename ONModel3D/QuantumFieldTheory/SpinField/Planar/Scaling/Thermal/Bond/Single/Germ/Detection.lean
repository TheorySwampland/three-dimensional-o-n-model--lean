module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.WordCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Polynomial

/-! A fixed interior reading that retains a power of the mesh forces
a subsequence with divergent weighted thermal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable Dipole)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {A H : Dipole}


variable {ρ ρ' c : ℝ}

theorem detect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q)
    {X : Observable} (hX : InteriorWord X) (hp : A.Admissible) (ho : Beyond A)
    (hc : 0 < c) (hr : 0 < ρ) (hr' : ρ < ρ')
    (hm : ∃ᶠ i in atTop,
      let Y := Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A
      c * (u i:ℝ)^(-ρ) ≤ mixedCov ν X Y) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun i => width 1 (u (k i)) ^ ρ' * D ν (width 1 (u (k i)))) atTop atTop :=
  witness hν hS hf h A (fun _ => word_loss hν hS h hX hp ho) hc hr hr' hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end

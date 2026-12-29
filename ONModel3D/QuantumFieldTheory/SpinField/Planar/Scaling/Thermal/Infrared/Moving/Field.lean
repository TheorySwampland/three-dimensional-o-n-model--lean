module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The moving row in component units represents compact moments even on overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open NonGaussian StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {S : LatticeFamily} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Y : FieldLaw 2} {Δ η c C : ℝ}

theorem field (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (hs : Scales Y Δ) (hc : Conformal (Reheat.componentKernel Y) Δ)
    (hg : Reheat.Growth η c C) (hη : 0 < η) (hc' : 0 < c) (hC : 0 < C) :
    let μ := Y.map (fun ω => Real.sqrt 2 • ω)
    FirstZero.RegularLaw μ ∧ RepresentsCompactMoments μ (Reheat.componentKernel Y) ∧
      Stress.ConformalLaw μ Δ ∧ Scales μ Δ ∧ Stress.WardMoments μ := by
  let d : Spacing := ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  let μ := Y.map (fun ω => Real.sqrt 2 • ω)
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := d.val))
  have hm : FirstZero.RegularLaw μ := by
    refine FirstZero.RegularLaw.of_limit (fun i => ?_) hl
    change FirstZero.RegularLaw (FirstZero.Orbit.change d
      (law (XY.freeState (b i)) S (fun _ => z i) (a i)))
    rw [← FirstZero.Orbit.law_adjust _ hS]
    exact Length.Newton.Reconstruction.law_regular (Length.Return.Active.band (b i)) hS _ _
  have hk : RepresentsCompactMoments μ (Reheat.componentKernel Y) := by
    intro n l f hf
    obtain ⟨hi,he⟩ := Reheat.Integral.represent h hS hg hη hc' hC l hf
    have ha : (fun x => Reheat.componentKernel Y n l x * ∏ j, f j (x j)) =ᵐ[volume]
        (fun x => Real.sqrt 2 ^ n * (Equator.Magnetic.kernel Y n l x * ∏ j, f j (x j))) := by
      filter_upwards [ae_injective_config n] with x hx
      rw [Reheat.component_eq h hS l hx, mul_assoc]
    refine ⟨(hi.const_mul _).congr ha.symm, ?_⟩
    dsimp only [μ]
    rw [mixedMoment_map_smul, integral_congr_ae ha, integral_const_mul]
    exact congrArg ((Real.sqrt 2)^n * ·) he
  obtain ⟨M,W,hr,_⟩ := h.canonical hS hs
  have hd := Collision.scales_adjust hs d
  exact ⟨hm, hk, Equator.Rigid.conformal_law hm hr hd hc hk, hd, Stress.wardMoments_of_limit hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end

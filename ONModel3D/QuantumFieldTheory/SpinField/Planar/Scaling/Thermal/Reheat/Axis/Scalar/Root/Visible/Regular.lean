module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Invariant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The narrow observation uses a thermal realization in its own
magnetic unit, with compact moment densities for every magnetic word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {η c C : ℝ}

theorem regular (h : Realization S b a z Q) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    FirstZero.RegularLaw (Infrared.Moving.unitLaw Q) ∧
      RepresentsCompactMoments (Infrared.Moving.unitLaw Q) (componentKernel Q) := by
  let d : Spacing := ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := d.val))
  refine ⟨FirstZero.RegularLaw.of_limit (fun i => ?_) hl, ?_⟩
  · change FirstZero.RegularLaw (FirstZero.Orbit.change d
      (law (XY.freeState (b i)) S (fun _ => z i) (a i)))
    rw [← FirstZero.Orbit.law_adjust _ hS]
    exact Length.Newton.Reconstruction.law_regular (Length.Return.Active.band (b i)) hS _ _
  · intro n l f hf
    obtain ⟨hi,he⟩ := Integral.represent h hS hg hη hc hC l hf
    have ha : (fun x => componentKernel Q n l x * ∏ j, f j (x j)) =ᵐ[volume]
        (fun x => (Real.sqrt 2)^n * (Equator.Magnetic.kernel Q n l x * ∏ j, f j (x j))) := by
      filter_upwards [ae_injective_config n] with x hx
      rw [Reheat.component_eq h hS l hx,mul_assoc]
    refine ⟨(hi.const_mul _).congr ha.symm,?_⟩
    rw [Infrared.Moving.unitLaw,mixedMoment_map_smul,integral_congr_ae ha,integral_const_mul]
    exact congrArg ((Real.sqrt 2)^n * ·) he

theorem narrow (h : Realization S b a z Q) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    ∃ (u : Spacing) (Y : FieldLaw 2), Realization S b (lens ∘ a) (gain u ∘ z) Y := by
  have hs : (0 : ℝ) < 1/32 := by norm_num
  have hp := (h.strict hS hg hη hc hC).positive (1/32) hs
  let u : Spacing := ⟨(Real.sqrt (profile Q (1/32)))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr hp)⟩
  exact ⟨u,Infrared.zoom Q (profile Q) (1/32),h.dilate hS hg hη hc hs hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

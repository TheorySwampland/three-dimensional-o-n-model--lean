module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Response
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic

/-! Restore the critical probe unit after reading both dipoles in the
normalized spin law. The two centers are rescaled in the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}

open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation


open Collision (moment_map_smul)
open Reheat.Reconstruction hiding value inverted

theorem spin_cov (Q : FieldLaw 2) (H A : Infrared.Dipole) :
    dipoleCov (spinLaw Q) H A = Bond.Stationary.factor Q^4 * dipoleCov Q H A := by
  simp only [spinLaw,dipoleCov,moment_map_smul,List.length_cons,List.length_nil]
  norm_num [← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

theorem physical {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hg : Dose.Leg.Geometry (normalizedKernel Q) (dimension f Q)) (hw' : Windows A H) :
    Tendsto (fun k => one Q (dimension f Q) A H k / Moment.weight (candidate f Q) k)
      atTop (𝓝 (exterior hg (candidate f Q) A * strength hg (candidate f Q) H /
        ((2:ℝ)^(candidate f Q))^2 / Bond.Stationary.factor Q^4)) := by
  obtain ⟨_,hh⟩ := Growth.of_twist hν Current.bounded_twist
  have hp := Bond.Stationary.factor_pos (hh.unit hν hS hf h.cluster)
  refine ((response hν hS hf hw h hg hw').div_const (Bond.Stationary.factor Q ^ 4)).congr fun k => ?_
  rw [one,spin_cov,one]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end

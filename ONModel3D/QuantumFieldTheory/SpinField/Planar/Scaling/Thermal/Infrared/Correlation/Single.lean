module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Leading

/-! The signed finite-difference test for one physical pair of windows,
with a positive endpoint coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (Regular weight_pos weight_pow)
variable {h : Dose.Leg.Geometry K Δ} {e a : ℝ} {w : Layout}

variable {S : LatticeFamily}

def one (P : FieldLaw 2) (Δ : ℝ) (A H : Dipole) (k : ℕ) :=
  ((2:ℝ)^k)^(2*Δ) * dipoleCov P H (A.scale (2^k))

def remainder (s : ℕ → ℝ) (e a x : ℝ) (k : ℕ) :=
  (s k - Moment.weight e k * x) / Moment.weight a k

theorem single_result (hS : IsRawField S) (hP : P ∈ Reheat.family S)
    (ht : Scales P Δ) (hc : Conformal (Reheat.componentKernel P) Δ)
    {hg : Dose.Leg.Geometry (Reheat.componentKernel P) Δ} (hl : Level hg e a)
    (hw : Windows A H) :
    ∃ x > (0:ℝ), Regular (remainder (one P Δ A H) e a x) (bound A H) := by
  have hh (k : ℕ) := smear hS hP ht hc k (hw.apart (one_le_pow₀ one_le_two)) hw.shell
  have hi (k) := (hh k).1
  refine ⟨_,value_positive hw hl hi,?_⟩
  have hv := value_integrable hw hl hi
  have hf (k : ℕ) : Integrable (fun w => error hg e a A H w k) :=
    ((hi k).sub (hv.const_mul _)).div_const _
  have he (k : ℕ) : remainder (one P Δ A H) e a (∫ w, value hg e A H w) k =
      ∫ w, error hg e a A H w k := by
    unfold error
    rw [integral_div,integral_sub (hi k) (hv.const_mul _),integral_const_mul,
      remainder,one,(hh k).2]
  have hb : Integrable (fun w => mass A H w * 144) := hw.integrable.mul_const _
  have hr := integrated hf he hb (Eventually.of_forall (at_point hw hl))
  rw [integral_mul_const] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end

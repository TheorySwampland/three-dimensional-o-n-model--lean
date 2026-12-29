module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Radial
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Take the finite cubic average of the inner observation, with the
same outer window and singlet floor for every orientation. -/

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

theorem finite_sum {ι : Type} [Fintype ι] {s : ι → ℕ → ℝ} {D : ι → ℝ}
    (hr : ∀ i, Regular (s i) (D i)) :
    Regular (fun k => ∑ i, s i k) (∑ i, D i) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hi (f : ι → ℝ) : Integrable f Measure.count :=
    integrable_count_iff.mpr (hasSum_fintype _).summable
  have hh := integrated (f := s) (fun k => hi _) (fun k => (integral_count _).symm)
    (hi D) (Eventually.of_forall hr)
  rwa [integral_count] at hh

theorem at_one (H : Dipole) : H.scale 1 = H := by
  have he (f : RealTest) : resize f 1 = f := by
    ext x
    rw [resize_apply _ one_pos,one_pow,inv_one,one_smul,one_mul]
  exact Prod.ext (he H.1) (he H.2)

def budget (A H : Dipole) := (∑ γ : Cubic, bound A (H.rotate γ)) / 48

theorem budget_pos (hw : Windows A H) : 0 < budget A H := by
  have hn : Finset.univ.Nonempty (α := Cubic) := Finset.card_pos.mp (by
    rw [Finset.card_univ,card_cubic]
    decide)
  exact div_pos (Finset.sum_pos (fun γ _ => (hw.rotate γ).bound_pos) hn) (by norm_num)

theorem average (P : FieldLaw 2) (Δ : ℝ) (A H : Dipole) (k : ℕ) :
    covariance P (fun r => r^(-2*Δ)) H A 1 (2^k) =
      (∑ γ : Cubic, one P Δ A (H.rotate γ) k) / 48 := by
  rw [covariance,Real.one_rpow,mul_one,neg_mul,
    Real.rpow_neg (by positivity : (0:ℝ) ≤ 2^k)]
  simp only [at_one,one,← Finset.mul_sum,div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem result (hS : IsRawField S) (hP : P ∈ Reheat.family S)
    (ht : Scales P Δ) (hc : Conformal (Reheat.componentKernel P) Δ)
    {hg : Dose.Leg.Geometry (Reheat.componentKernel P) Δ} {α : ℝ}
    (hl : Level hg e (e+4*α)) (hα : 0 < α) (hw : Windows A H) :
    Moment.Test P H A Δ e α (budget A H) := by
  choose x hx he using fun γ => single_result hS hP ht hc hl (hw.rotate γ)
  have hn : Finset.univ.Nonempty (α := Cubic) := Finset.card_pos.mp (by
    rw [Finset.card_univ,card_cubic]
    decide)
  have hp : 0 < (∑ γ, x γ)/48 := div_pos (Finset.sum_pos (fun γ _ => hx γ) hn) (by norm_num)
  refine (Moment.test_iff hα).mpr ⟨_,hp,Moment.radial_iff.mp ?_⟩
  rw [show budget A H = (48:ℝ)⁻¹ * (∑ γ : Cubic, bound A (H.rotate γ)) from
    div_eq_inv_mul _ _]
  refine scaled (finite_sum he) (by norm_num) ?_
  intro k
  simp only [Moment.residual,average,mul_one,remainder,← Finset.sum_div,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end

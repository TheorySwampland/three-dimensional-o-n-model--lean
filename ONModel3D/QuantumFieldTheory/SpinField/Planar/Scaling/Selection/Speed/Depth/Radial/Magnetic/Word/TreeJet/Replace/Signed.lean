module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Arrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! A common absolute sum of the original signed weights controls both template prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}


variable {I : Type} [Fintype I] {v : I → ℝ} {A B : I → Observable} {U : ℝ}

theorem signed_prediction (ha : ∀ i, IsBoundedObservable (A i))
    (hb : ∀ i, IsBoundedObservable (B i))
    (hv : ∑ i, |v i| ≤ U) (hc : 0 ≤ C)
    (h : ∀ i, prediction (A i - B i) n ≤ C) :
    prediction ((∑ i, v i • A i) - ∑ i, v i • B i) n ≤ U*C := by
  simp only [← sum_sub_distrib,← smul_sub]
  refine (prediction_finsetSum_le n _ (fun i => ((ha i).sub (hb i)).smul _) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hc)
  rw [sum_mul]
  exact sum_le_sum fun i _ => (prediction_smul ..).trans_le
    (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem signed_outer (ha : ∀ i, IsBoundedObservable (A i))
    (hb : ∀ i, IsBoundedObservable (B i))
    (hv : ∑ i, |v i| ≤ U) (hc : 0 ≤ C) (hh : IsBoundedObservable H)
    (h : ∀ i, |∫ σ, (A i - B i) σ * H σ ∂μ.toMeasure| ≤ C) :
    |∫ σ, ((∑ i, v i • A i) - ∑ i, v i • B i) σ * H σ ∂μ.toMeasure| ≤ U*C := by
  have hi (i : I) (_ : i ∈ univ) := ((((ha i).sub (hb i)).mul hh).integrable μ).const_mul (v i)
  simp only [← sum_sub_distrib,← smul_sub,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun i => |v i| * C)
    fun i _ => ?_).trans ?_)
  · rw [integral_const_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hv hc

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene)
open QFTInfra.Foundation (Point)

theorem actual_bounded {κ : Type} {F : Flow.Frame κ} {t : F.Tone}
    (hν : IsFreeBoundaryState betaChi μ) (R : Spacing) (b : Book κ) (T : ℝ) (B : ℕ)
    (i : Chain (Contact.form t)) (k : ℕ) (w : Pattern) (y : Fin w.length → Point 2) :
    IsBoundedObservable (actual hν R b T B t i k w y) := by
  rw [actual_eq]
  exact word_bounded (fun _ _ => source_bounded.translate _)

def loss (L : ℕ) (U C D : ℝ) := U * L * C * D^L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end

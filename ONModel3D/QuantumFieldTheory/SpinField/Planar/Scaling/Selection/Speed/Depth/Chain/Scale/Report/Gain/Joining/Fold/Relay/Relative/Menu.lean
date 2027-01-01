module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Identify the product of separated real menus on the measured finite table with its physical integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}


variable {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}
    {r ε H ξ : ℝ} {k : ℕ}

theorem reading_local {Y : Menu (↥S → A)} (h : ∀ i, (Y.p i).Housed P z m) :
    DependsOn (Y.reading P z) (box m : Set Site) := by
  intro σ τ he
  simp only [Menu.reading,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun i _ => congrArg (Y.w i • ·) (h i (Y.g i) he)

theorem observed_row (Q : Model (↥S → A)) (Y : Menu (↥S → A)) (f : I → ℝ) :
    Q.mass (discrete R f * Y.observed) = Y.row Q R f := by
  rw [mul_comm,Menu.observed_mul,Menu.row]
  refine sum_congr rfl fun i _ => congrArg (Y.w i * ·) ?_
  have hi := congrArg (fun x : Direction => coeff 0 x)
    (Menu.mean_pair Q (Y.p i) R (Y.g i) f)
  simpa only [Model.mean,coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C]
    using hi.symm

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem observed_pair (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (Y Z : Menu (↥S → A)) (hy : ∀ i, (Y.p i).Uses Uᶜ) (hz : ∀ i, (Z.p i).Uses U) :
    Q.mass (Y.observed * Z.observed) =
      ∫ σ, Y.reading P z σ * Z.reading P z σ ∂ν.toMeasure := by
  rw [mul_comm,Menu.observed_mul]
  have hi (i : Z.ι) (_ : i ∈ univ) : Integrable
      (fun σ => Z.w i * (Y.reading P z σ * (Z.p i).shifted P z (Z.g i) σ))
      ν.toMeasure :=
    ((Y.bounded.mul ((Z.p i).shifted_bounded P z _)).integrable _).const_mul _
  conv_rhs =>
    enter [2,σ]
    rw [show Z.reading P z σ = ∑ i, Z.w i * (Z.p i).shifted P z (Z.g i) σ by
      simp only [Menu.reading,Finset.sum_apply,Pi.smul_apply,smul_eq_mul],mul_sum]
    arg 2
    ext i
    rw [mul_left_comm]
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun i _ => ?_
  rw [observed_row,Y.row_eq (z := z) hν hm hy (hz i) disjoint_compl_left,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end

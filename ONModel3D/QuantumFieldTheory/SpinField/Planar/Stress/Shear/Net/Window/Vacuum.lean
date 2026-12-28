module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Average

/-! The zero-leg window is the vacuum. Centering the ordinary
observable therefore removes exactly its vacuum pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open Scaling QFTInfra.Field.CorrelationFunction
open Shear.Positive (vacuum)
open Insertion.Radial (Good vector)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

def empty : Block := ⟨0,Fin.elim0,Fin.elim0⟩

theorem empty_valid : empty.valid :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

theorem empty_raw (hm : HasProducts μ) (Δ : ℝ) (r : Spacing) (x : Point 2) :
    raw hm ((empty.invert Δ).place Δ r x) = Law.constant μ := by
  apply Lp.ext
  filter_upwards [Law.product_ae hm ((empty.invert Δ).place Δ r x).tests,
    Law.constant_ae μ] with ω hp he
  refine hp.trans (Eq.trans ?_ he.symm)
  exact Fintype.prod_empty (ι := Fin 0) _

theorem empty_radial (hc : (magneticExtension K).IsConformal (fun _ => Δ)) :
    radial K Δ empty = vacuum K Δ := by
  rw [radial_eq hc empty_valid]
  change (∫ y : Config 2 0, (∏ i : Fin 0, empty.f i (y i)) •
    state (magneticExtension K) Δ empty.l y) = _
  have hv : (volume : Measure (Config 2 0)) = Measure.dirac emptyWord.point :=
    Measure.volume_pi_eq_dirac (x := emptyWord.point)
  rw [hv, integral_dirac, Fintype.prod_empty, one_smul]
  change state (magneticExtension K) Δ emptyWord.label emptyWord.point = _
  rw [state, dite_eq_left emptyWord.good]
  rfl

theorem contraction_vacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (x : Point 2) (r : Spacing) (P : localSpace μ x r.val) :
    ⟪contraction hν hS h hm x r P,vacuum K Δ⟫ = ⟪Law.constant μ,(P : Space μ)⟫ := by
  have he := contraction_inner hν hS h hm x r P (interior_of_valid empty_valid)
  rw [empty_raw, empty_radial (magneticExtension_conformal hν hS h), real_inner_comm] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Ratio

/-! Independence of the inside and outside readings after a complete cut,
in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Stress.Fixed.Construction.Reverse.Piece
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open Detect.Door
open Critical.Cut (crossing mem_crossing)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {Λ : Finset Site}

theorem split (hν : Row β ν)
    (ho : ∀ e ∈ D, e.1 ∉ Λ ∧ target e ∉ Λ)
    (hf : Continuous F) (hs : DependsOn F (Λ : Set Site))
    (hg : Continuous G) (he : Exterior Λ G) :
    cut β ν (D ∪ crossing Λ) (fun σ => F σ * G σ) =
      (∫ σ, F σ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) *
        cut β ν (D ∪ crossing Λ) G := by
  have hd := (disjoint_crossing ho).symm
  have h := Door.integral_cut_free hν hf hs (hg.fun_mul (continuous_tilt (β := β) D))
    (he.mul (Exterior.tilt (β := β) ho))
  rw [Finset.union_comm]
  apply mul_right_cancel₀ (cut_tilt_pos ν hd).ne'
  rw [← insert_tilt ν hd, mul_assoc, ← insert_tilt ν hd]
  unfold cut
  simp_rw [mul_assoc (F _) (G _) (tilt β D _), mul_comm (G _ * tilt β D _) (factor β ν _ _)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece
end

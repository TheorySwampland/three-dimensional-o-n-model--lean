module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Ratio

/-! Independence across the newly cut inner boundary after arbitrary
earlier deletions on its exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory Filter NonGaussian WallGate
open scoped Topology

open WallGate.Door
open Critical.Cut (crossing mem_crossing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D J K : Finset LatticeBond}
  {A B S I : Finset Site} {F G : Observable} {M δ : ℝ} {Λ : Finset Site}

theorem disjoint_crossing (ho : ∀ e ∈ D, e.1 ∉ Λ ∧ target e ∉ Λ) :
    Disjoint D (crossing Λ) := by
  apply Finset.disjoint_left.mpr
  intro e he hh
  rcases mem_crossing.mp hh with h | h
  · exact (ho e he).1 h.1
  · exact (ho e he).2 h.2

theorem split (hν : IsFreeBoundaryState betaChi ν)
    (ho : ∀ e ∈ D, e.1 ∉ Λ ∧ target e ∉ Λ)
    (hf : Continuous F) (hs : DependsOn F (Λ : Set Site))
    (hg : Continuous G) (he : Exterior Λ G) :
    cut ν (D ∪ crossing Λ) (fun σ => F σ * G σ) =
      (∫ σ, F σ ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) *
        cut ν (D ∪ crossing Λ) G := by
  have hd := (disjoint_crossing ho).symm
  have h := Door.integral_cut_free hν hf hs (hg.fun_mul (continuous_tilt D))
    (he.mul (Exterior.tilt ho))
  rw [Finset.union_comm]
  apply mul_right_cancel₀ (cut_tilt_pos ν hd).ne'
  rw [← insert_tilt ν hd, mul_assoc, ← insert_tilt ν hd]
  unfold cut
  simp_rw [mul_assoc (F _) (G _) (tilt D _), mul_comm (G _ * tilt D _) (factor ν _ _)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Piece
end

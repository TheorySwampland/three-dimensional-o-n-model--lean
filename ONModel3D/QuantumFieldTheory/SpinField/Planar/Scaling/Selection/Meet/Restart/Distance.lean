module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Array

/-! Compare two real sensors, allowing their geometric indices to
be written differently. The same angular configuration is used in
both tests. No independence of letters after mixing is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open MeasureTheory Finset Filter
open Recovery.Letter
open scoped Classical Topology

variable {A : Type} [Fintype A] {c d : Site} {M L N : ℕ}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Sensor A c M) (Q : Sensor A d L)

def distance (i : Site) (σ : SpinConfiguration 2) :=
  ∑ a, |(P.read σ i).mass a - (Q.read σ i).mass a|

theorem distance_integrable (i : Site) : Integrable (distance P Q i) ν.toMeasure := by
  refine integrable_finsetSum _ fun a _ => Integrable.abs (Integrable.sub ?_ ?_)
  · exact ((integrable_const (1 : ℝ)).mono'
      (P.measurable i a).aestronglyMeasurable (.of_forall fun σ => by
        rw [Real.norm_eq_abs,abs_of_pos ((P.read σ i).positive a)]
        exact (P.read σ i).le_one a))
  exact ((integrable_const (1 : ℝ)).mono'
    (Q.measurable i a).aestronglyMeasurable (.of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_of_pos ((Q.read σ i).positive a)]
      exact (Q.read σ i).le_one a))

theorem weight_distance (v : Word A N) (σ : SpinConfiguration 2) :
    |P.weight v σ - Q.weight v σ| ≤ ∑ i : ↥(box N), distance P Q i.val σ := by
  refine le_trans (single_le_sum (f := fun w : Word A N =>
    |P.weight w σ - Q.weight w σ|) (fun _ _ => abs_nonneg _) (mem_univ v)) ?_
  exact Change.array_le (fun i : ↥(box N) => P.read σ i.val) (fun i => Q.read σ i.val)

theorem mass_distance (v : Word A N) :
    |P.mass ν v - Q.mass ν v| ≤
      ∑ i : ↥(box N), ∫ σ, distance P Q i.val σ ∂ν.toMeasure := by
  have hi := (P.weight_test v).integrable ν.toMeasure
  have hj := (Q.weight_test v).integrable ν.toMeasure
  have ht (i : ↥(box N)) (_ : i ∈ univ) := distance_integrable ν P Q i.val
  rw [Sensor.mass,Sensor.mass,← integral_sub hi hj,← integral_finsetSum _ ht]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hi.sub hj).abs (integrable_finsetSum _ ht) (weight_distance P Q v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

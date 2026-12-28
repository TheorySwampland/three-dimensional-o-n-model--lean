module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Adjoint

/-! # Lattice force and local circulation of a magnetic word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ}
    {a : Spacing} {B : ℝ} {U : Discrete.Raw}
    {l : Fin n → Fin 2} {x : Fin n → Site}

open Equator.Trace

/-- The contribution of the marked spin to the one-step variation. -/
def jump (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (x : Fin n → Site) (i : Fin n) (j : Fin 3) : ℝ :=
  spinMoment ν l (x + Estimate.step i j 1) -
    spinMoment ν l (x + Estimate.step i j (-1))

def source (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (x : Fin n → Site) (j : Fin 3) (y : Site) : ℝ :=
  ∑ i, spike (x i) y * jump ν l x i j

def correlation (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) : Difference.Tensor :=
  fun i j => Discrete.moment ν l x (fun σ => U σ i j)

def force (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) : Fin 3 → Site → ℝ :=
  source ν l x + Difference.flux (correlation ν U l x)

def circulation (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw)
    (l : Fin n → Fin 2) (x : Fin n → Site) (i j : Fin 3) (y : Site) : ℝ :=
  pair (frame i j y) (force ν U l x) (loop i j y)

theorem circulation_eq (i j : Fin 3) (y : Site) :
    circulation ν U l x i j y =
      delta i (force ν U l x j) y - delta j (force ν U l x i) y :=
  Difference.curl _ _ _ _

theorem flux_eq (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (a : Spacing) (j : Fin 3) (y : Site) :
    Difference.flux (correlation ν U l x) j y =
      2 * a.val * a.val^3 * Discrete.moment ν l x (Discrete.vector a U j) y := by
  rw [Difference.flux,Difference.divergence,Discrete.moment_vector l x hν hU,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : 0 < a.val := a.property
  change Discrete.moment ν l x (fun σ => U σ i j) (y + axisStep i) -
    Discrete.moment ν l x (fun σ => U σ i j) (y - axisStep i) = _
  rw [Discrete.diff,Discrete.tensor,Discrete.moment_smul,Discrete.moment_smul]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Force

/-! Local circulation after summing the entire signed table. The spin
terms move only the distinguished leg. The tensor terms use the same
magnetic packet at each of the shifted sensor positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Difference (spike delta)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} (B : Finset Site)
    (W : Fin n → Site → ℝ) (l : Fin n → Fin 2)
    {r : ℕ} {C : ℝ} {U : Discrete.Raw}

def contact (ν : ProbabilityMeasure (SpinConfiguration 2)) (j : Fin 3) (y : Site) :=
  ∑ i, (if y ∈ B then W i y else 0) * delta j (signal ν B W l i) y

def tensor (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw) :
    Difference.Tensor := fun i j y =>
  ∫ σ, move y (fun τ => U τ i j) σ * packet B W l σ ∂ν.toMeasure

def field (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw) (j : Fin 3) (y : Site) :=
  contact B W l ν j y + Difference.flux (tensor B W l ν U) j y

theorem smear_source (j : Fin 3) (y : Site) :
    smear B W (fun x => Ward.source ν l x j y) = contact B W l ν j y := by
  unfold Ward.source contact
  rw [smear_sum B W Finset.univ (fun i x => spike (x i) y * Ward.jump ν l x i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Ward.jump, step, mul_sub, smear_sub, impulse, delta, Difference.step]
  simp [sub_eq_add_neg, Pi.single_neg]

theorem smear_flux (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (j : Fin 3) (y : Site) :
    smear B W (fun x => Difference.flux (Ward.correlation ν U l x) j y) =
      Difference.flux (tensor B W l ν U) j y := by
  unfold Difference.flux Difference.divergence
  rw [smear_sum B W Finset.univ
    (fun i x => delta i (Ward.correlation ν U l x i j) y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (hU.state i j).1.integrable (by norm_num)
  simp only [delta, Ward.correlation, smear_sub, smear_moment B W l hν hi, tensor]

theorem smear_force (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (j : Fin 3) (y : Site) :
    smear B W (fun x => Ward.force ν U l x j y) = field B W l ν U j y := by
  simp only [Ward.force, Pi.add_apply, smear_add, smear_source, smear_flux B W l hν hU, field]

def curl (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Discrete.Raw)
    (i j : Fin 3) (y : Site) :=
  delta i (field B W l ν U j) y - delta j (field B W l ν U i) y

theorem smear_circulation (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r C) (i j : Fin 3) (y : Site) :
    smear B W (fun x => Ward.circulation ν U l x i j y) = curl B W l ν U i j y := by
  simp only [Ward.circulation_eq, delta, smear_sub, smear_force B W l hν hU, curl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end

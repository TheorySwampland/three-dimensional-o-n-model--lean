module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! The first absolute moment of the exterior joint charges is controlled by a single wall prediction. The estimate is uniform in the number of exterior outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset MeasureTheory NonGaussian Critical Stress.Fixed Stress.Fixed.Construction TreeJet
open StatisticalMechanics PhaseDiagram
open WallGate.Door (predict)
open TreeJet.Replace (relocate)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {J : Type} [Fintype J] {d : ℕ} {ν : State} {M : ℝ}
    {Y : J → Observable} {X : Observable} {z : Site}

theorem sum_bound (ν : State) (hx : IsBoundedObservable X)
    (hy : ∀ i, IsBoundedObservable (Y i)) (hp : ∀ i σ, 0 ≤ Y i σ)
    (ht : ∀ σ, ∑ i, Y i σ = 1) :
    ∑ i, |∫ σ, X σ * Y i σ ∂ν.toMeasure| ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
  have hi (i : J) (_ : i ∈ univ) : Integrable (fun σ => |X σ * Y i σ|) ν.toMeasure :=
    ((hx.mul (hy i)).integrable ν).abs
  refine (sum_le_sum (s := univ) fun i _ =>
    abs_integral_le_integral_abs (f := fun σ => X σ * Y i σ) (μ := ν.toMeasure)).trans_eq ?_
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [abs_mul,abs_of_nonneg (hp _ σ),← mul_sum,ht, mul_one]

theorem sum_prediction (hν : IsFreeBoundaryState betaChi ν) (hm : Forward ν M)
    (hd : 0 < d) (hx : IsBoundedObservable X) (hu : DependsOn X (box d : Set Site))
    (hy : ∀ i, IsBoundedObservable (Y i)) (hp : ∀ i σ, 0 ≤ Y i σ)
    (ht : ∀ σ, ∑ i, Y i σ = 1)
    (he : ∀ i, DependsOn (Y i) (StatisticalMechanics.move z (box d) : Set Site)ᶜ) :
    ∑ i, |∫ σ, relocate z X σ * Y i σ ∂ν.toMeasure| ≤ M * prediction X d := by
  have hb := hx.gibbsAverage (box (d-1))
  have hs := (wall_dependsOn hd hx.1 hu).mono (coe_subset.mpr sdiff_subset)
  have hv : MeasurePreserving (StatisticalMechanics.shift z) ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary _
  simp_rw [fun i => (Replace.full hν _).at_site hx (hy i) (he i)]
  refine (sum_bound ν (hb.translate z) hy hp ht).trans ?_
  rw [prediction_wall hx.1 d]
  change (∫ σ, |gibbsAverage (box (d-1)) X (StatisticalMechanics.shift z σ)| ∂ν.toMeasure) ≤ _
  rw [← integral_map hv.aemeasurable hb.1.abs.aestronglyMeasurable,hv.map_eq]
  exact (hm.2 d hd _ hb hs).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end

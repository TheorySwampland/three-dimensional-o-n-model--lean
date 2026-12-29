module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Step

/-! # Forward secants at two independently translated stress entries

The first translation is transferred to the second entry using
stationarity. The resulting displacement is the endpoint minus the
starting point in each of the four terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open QFTInfra.LatticeMaximalCorrelation (incr)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw}

def cross (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw) (j i k : Fin 3) (z : Site) :=
  ∫ σ, U σ i j * U (fun x => σ (z+x)) k j ∂ν.toMeasure

theorem translated_cross (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (j i k : Fin 3) (a b : Site) :
    (∫ σ, U (moveSpin a σ) i j * U (moveSpin b σ) k j ∂ν.toMeasure) =
      cross ν U j i k (b-a) := by
  have h := Displacement.shift_mean hν
    ((hb i j).1.mul ((hb k j).translate (b-a)).1) a
  have he (σ : SpinConfiguration 2) :
      moveSpin (b-a) (moveSpin a σ) = moveSpin b σ := by
    funext y
    change σ (a+(b-a+y)) = σ (b+y)
    congr 1
    abel
  refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans h
  change _ = U (moveSpin a σ) i j * U (moveSpin (b-a) (moveSpin a σ)) k j
  rw [he]

theorem cross_difference (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (j i k : Fin 3) (a b c : Site) :
    (∫ σ, (U (moveSpin a σ) i j - U σ i j) *
      (U (moveSpin b σ) k j - U (moveSpin c σ) k j) ∂ν.toMeasure) =
    cross ν U j i k (b-a) - cross ν U j i k b -
      cross ν U j i k (c-a) + cross ν U j i k c := by
  let X : Observable := fun σ => U σ i j
  let Y : Observable := fun σ => U σ k j
  have hx : IsBoundedObservable X := hb i j
  have hy : IsBoundedObservable Y := hb k j
  have hw := (hx.translate a).sub hx
  have ht (b : Site) :
      (∫ σ, (U (moveSpin a σ) i j - U σ i j) * U (moveSpin b σ) k j ∂ν.toMeasure) =
        cross ν U j i k (b-a) - cross ν U j i k b := by
    simp only [sub_mul]
    refine (integral_sub (((hx.translate a).mul (hy.translate b)).integrable ν)
      ((hx.mul (hy.translate b)).integrable ν)).trans ?_
    change (∫ σ, U (moveSpin a σ) i j * U (moveSpin b σ) k j ∂ν.toMeasure) - _ = _
    rw [translated_cross hν hb]
    rfl
  simp only [mul_sub]
  refine (integral_sub ((hw.mul (hy.translate b)).integrable ν)
    ((hw.mul (hy.translate c)).integrable ν)).trans ?_
  exact (congrArg₂ (· - ·) (ht b) (ht c)).trans (by abel)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end

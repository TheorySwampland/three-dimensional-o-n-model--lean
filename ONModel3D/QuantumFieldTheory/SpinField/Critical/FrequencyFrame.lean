module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Bochner

/-! Push a lattice spectrum to two transverse angles and one normal
angle. No invertibility is required: the diagonal frame has index two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology

abbrev TransverseTorus := UnitAddTorus (Fin 2)

def along (x : Site) (p : FrequencyTorus) : UnitAddCircle := ∑ i, x i • p i

theorem continuous_along (x : Site) : Continuous (along x) :=
  continuous_finsetSum _ fun i _ => (continuous_zsmul _).comp (continuous_apply i)

theorem fourier_along (n : ℤ) (v : Site) (p : FrequencyTorus) :
    fourier n (along v p) = mFourier (n • v) p := by
  unfold along
  rw [fourier_apply,Finset.smul_sum]
  simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,Pi.smul_apply,smul_smul,zsmul_eq_mul,
    Int.cast_id]
  generalize (Finset.univ : Finset (Fin 3)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi h =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,AddCircle.toCircle_add,Circle.coe_mul,h]

def transverseSite (u : Fin 2 → Site) (z : Fin 2 → ℤ) : Site :=
  ∑ i, z i • u i

def frequencyFrame (u : Fin 2 → Site) (v : Site) (p : FrequencyTorus) :
    TransverseTorus × UnitAddCircle := (fun i => along (u i) p, along v p)

theorem continuous_frequencyFrame (u : Fin 2 → Site) (v : Site) :
    Continuous (frequencyFrame u v) :=
  (continuous_pi fun i => continuous_along (u i)).prodMk (continuous_along v)

theorem mFourier_transverse (u : Fin 2 → Site) (z : Fin 2 → ℤ) (p : FrequencyTorus) :
    mFourier z (fun i => along (u i) p) = mFourier (transverseSite u z) p := by
  change (∏ i, fourier (z i) (along (u i) p)) = _
  simp only [fourier_along,Fin.prod_univ_two,transverseSite,Fin.sum_univ_two,mFourier_add]

def frameLaw (ρ : ProbabilityMeasure FrequencyTorus) (u : Fin 2 → Site) (v : Site) :
    ProbabilityMeasure (TransverseTorus × UnitAddCircle) :=
  ρ.map (frequencyFrame u v)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus}

theorem RepresentsSpinCorrelation.frame_moment (h : RepresentsSpinCorrelation ν ρ)
    (u : Fin 2 → Site) (v : Site) (z w : Fin 2 → ℤ) (n : ℕ) :
    (∫ q, (mFourier z q.1 * conj (mFourier w q.1)) * fourier (n:ℤ) q.2
      ∂(frameLaw ρ u v).toMeasure) =
    (spinTwoPoint ν (n • v + (transverseSite u z - transverseSite u w)) : ℂ) := by
  have hc : Continuous (fun q : TransverseTorus × UnitAddCircle =>
      (mFourier z q.1 * conj (mFourier w q.1)) * fourier (n:ℤ) q.2) := by fun_prop
  rw [frameLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_frequencyFrame u v).measurable.aemeasurable hc.aestronglyMeasurable,← h]
  apply integral_congr_ae
  filter_upwards with p
  have he : (n:ℤ) • v = n • v := by ext i; simp
  simp only [frequencyFrame,mFourier_transverse,fourier_along,he,
    sub_eq_add_neg,mFourier_add,mFourier_neg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase

/-! Use the two Cartesian components of the ordinary XY spin for every magnetic slot. The real spin normalization is square root two times the normalized complex component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

open StatisticalMechanics.PhaseDiagram

theorem im_point (s : Spin 2) : XY.im (XY.point s) = s.val 1 := by
  have h := Complex.orthonormalBasisOneI_repr_apply (XY.complexCoord s.val)
  exact (congrFun ((congrArg (fun v : SpinSpace 2 => v.ofLp)
    (XY.complexCoord.symm_apply_apply s.val).symm).trans h) 1).symm

theorem coordinate (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ)
    (j : Fin 2) (x : Site) (σ : SpinConfiguration 2) :
    Real.sqrt 2 * Cartesian.part j (Cartesian.amplitude ν (2^i) .plus x σ) =
      realUnit ν i * (σ x).val j := by
  change Real.sqrt 2 * Cartesian.part j ((XY.point (σ x):ℂ) /
    ((Real.sqrt (Threshold.axial ν (2^i)):ℝ):ℂ)) = _
  fin_cases j
  · change _ = _ * (σ x).val 0
    rw [← Residence.re_point]
    simp [realUnit,Cartesian.part,Complex.div_ofReal_re,XY.re]
    ring
  change _ = _ * (σ x).val 1
  rw [← im_point]
  simp [realUnit,Cartesian.part,Complex.div_ofReal_im,XY.im]
  ring

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ)
    (l : Fin k → Fin 2) (X : Config 2 k) :=
  (Real.sqrt 2)^k * Cartesian.limit ν atTop v (fun _ => .plus) l X

theorem spin (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ)
    (l : Fin k → Fin 2) (x : Fin k → Site) :
    response ν i l x = (Real.sqrt 2)^k * Cartesian.lattice ν (2^i) (fun _ => .plus) l x := by
  simp only [response,spinMoment,Cartesian.lattice,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hh := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun j _ => coordinate ν i (l j) (x j) σ)
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using hh.symm

theorem moving (h : Limit.Joint ν η atTop v) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (l : Fin k → Fin 2) (hx : Function.Injective X) {z : ℕ → Fin k → Site}
    (hz : Lift atTop (v ∘ u) z X) :
    Tendsto (fun a => response ν (v (u a)) l (z a)) atTop (𝓝 (value ν v l X)) := by
  simp only [spin,value]
  exact (Cartesian.moving h hu _ _ hx hz).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end

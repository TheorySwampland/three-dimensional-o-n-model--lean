module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Probes

/-! At distinct positions the normalized magnetic pair is the axial profile for equal components and zero for unequal components. The same field reads it on any sufficiently small positive probes. -/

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

theorem location (h : Limit.Joint ν η atTop v) (l : Fin k → Fin 2) (hx : Function.Injective X) :
    Local ν v l X (value ν v l X) :=
  local_of_moving fun _ hu _ hz => moving h hu l hx hz

theorem double_site (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) (b d : Fin 2) (x y : Site) :
    response ν i ![b,d] ![x,y] =
      if b = d then twoPoint ν (y-x) / Threshold.axial ν (2^i) else 0 := by
  have h := Mesh.input_of_free hν
  simp only [response,spinMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases he : b = d
  · rw [he,ite_eq_left rfl,h.symmetric.coordinate_pair h.reflected.stationary d]
    rw [Threshold.twoPoint_eq,realUnit,div_pow,Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Threshold.axial_pos hν _).le]
    norm_num
  rw [ite_eq_right he,h.symmetric.coordinate_pair_zero he,mul_zero]

def covariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (b d : Fin 2)
    (X Y : Point 2) :=
  if b = d then Pair.profile ν atTop v .magnetic (Y-X) else 0

theorem two (h : Limit.Joint ν η atTop v) (b d : Fin 2) {Y Z : Point 2} (hy : Y ≠ Z) :
    Local ν v ![b,d] ![Y,Z] (covariance ν v b d Y Z) := by
  refine local_of_moving fun u hu x hx => ?_
  have he (n : ℕ) : x n = ![x n 0,x n 1] := by funext j; fin_cases j <;> rfl
  have hw (n) := double_site h.free (v (u n)) b d (x n 0) (x n 1)
  simp_rw [fun n => (congrArg (response ν (v (u n)) ![b,d]) (he n)).trans (hw n)]
  unfold covariance
  by_cases hd : b = d
  · simp only [ite_eq_left hd]
    have ha := h.restrict hu
    have hw := Pair.subtract ha .magnetic hy.symm (x := fun n => x n 1)
      (y := fun n => x n 0) (hx 1) (hx 0)
    rw [Pair.profile,h.same hu _ (Pair.distinct (sub_ne_zero.mpr hy.symm))] at hw
    exact hw
  simp only [ite_eq_right hd]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end

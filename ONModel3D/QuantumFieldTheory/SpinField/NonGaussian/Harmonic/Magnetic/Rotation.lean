module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Realization
public import NonzeroQFT.EuclideanPullback

/-! Orthogonal transformations act on the magnetic point values by moving the probes of the actual reconstructed field. Both orientations preserve volume. -/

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

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply IsUnitBumpAt)
open Critical.Rotation (probes probes_bump radius_tendsto productTest
  productTest_apply moment_product)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2}
    {Q : Matrix (Fin 3) (Fin 3) ℝ}

theorem preserving (hQ : Q.transpose * Q = 1) :
    MeasurePreserving (rotationPointEquiv Q hQ) volume volume := by
  have hd : Q.det^2 = 1 := by
    simpa only [sq,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using congrArg Matrix.det hQ
  have ha : |Q.det| = 1 := by
    rcases sq_eq_one_iff.mp hd with he|he <;> simp [he]
  have hn : Q.det ≠ 0 := fun h => by simp [h] at hd
  refine ⟨(rotationPointEquiv Q hQ).continuous.measurable,?_⟩
  change Measure.map Q.mulVec volume = volume
  rw [← Matrix.coe_mulVecLin,← Matrix.toLin'_apply',
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn,abs_inv,ha,inv_one,ENNReal.ofReal_one,one_smul]

theorem rotated (hQ : Q.transpose * Q = 1) {Y : Point 2} {r : ℝ}
    (hf : IsUnitBumpAt f (Q.mulVec Y) r) :
    IsUnitBumpAt (rotationRealTestCLM Q hQ f) Y
      (‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖ * r) := by
  let T := rotationPointEquiv Q hQ
  refine ⟨fun x => hf.nonneg (T x),?_,?_⟩
  · exact ((preserving hQ).integral_comp T.toHomeomorph.measurableEmbedding f).trans hf.mass
  intro x hx
  have hd : dist (T x) (T Y) ≤ r := Metric.mem_closedBall.mp (hf.support hx)
  have hb := T.symm.toContinuousLinearMap.le_opNorm (T x - T Y)
  rw [ContinuousLinearEquiv.coe_coe,map_sub,T.symm_apply_apply,T.symm_apply_apply] at hb
  rw [dist_eq_norm] at hd
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hb.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

theorem Realization.rotate (D : Realization ν v F) (hQ : Q.transpose * Q = 1)
    (l : Fin k → Fin 2) (w : Fin k → RealTest) :
    smear D.law l (fun i => rotationRealTestCLM Q hQ (w i)) = smear D.law l w := by
  let u := fun i => rotationRealTestCLM Q hQ (w i)
  have hm : D.moments k l (productTest u) = D.moments k l (productTest w) := by
    apply D.spin.os.euclidean _ _ Q 0 hQ
    intro x
    simp only [u,productTest_apply,rotationRealTestCLM_apply,add_zero]
  exact Complex.ofReal_injective ((moment_product D.spin.moments l u).symm.trans
    (hm.trans (moment_product D.spin.moments l w)))

theorem rotate (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hQ : Q.transpose * Q = 1) (l : Fin k → Fin 2) (hx : Function.Injective X) :
    value ν v l (fun i => Q.mulVec (X i)) = value ν v l X := by
  have hF := (Mesh.input_of_free h.free).normalized
  obtain ⟨D⟩ := realize h hF
  let T := rotationPointEquiv Q hQ
  let Y := T ∘ X
  have hu := (D.located h hη hF (location h l (T.injective.comp hx))).probe
  have ht : Tendsto (fun m => ‖T.symm.toContinuousLinearMap‖ * Critical.Rotation.radius m)
      atTop (𝓝 0) := by simpa using radius_tendsto.const_mul ‖T.symm.toContinuousLinearMap‖
  have hw := (D.located h hη hF (location h l hx)).read ht
    (fun m j => rotationRealTestCLM Q hQ (probes Y m j))
    (fun m j => rotated hQ (probes_bump Y m j))
  exact tendsto_nhds_unique hu (hw.congr fun m =>
    congrArg ((normal ν v)^k * ·) (D.rotate hQ l (probes Y m)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end

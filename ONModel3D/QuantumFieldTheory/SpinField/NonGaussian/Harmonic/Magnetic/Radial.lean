module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-! The magnetic kernel is a function of Euclidean distance. The physical radius here is distinct from the cube radius used to sample boxes. -/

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

open scoped InnerProductSpace

theorem value_pair (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (b d : Fin 2) {Y Z : Point 2} (hy : Y ≠ Z) :
    value ν v ![b,d] ![Y,Z] = covariance ν v b d Y Z := by
  have hinj : Function.Injective ![Y,Z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy,Ne.symm hy]
  have hF := (Mesh.input_of_free h.free).normalized
  obtain ⟨D⟩ := realize h hF
  exact tendsto_nhds_unique (D.located h hη hF (location h _ hinj)).probe
    (D.located h hη hF (two h b d hy)).probe

def green (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) :=
  Pair.profile ν atTop v .magnetic

theorem origin (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    {Y : Point 2} (hy : Y ≠ 0) :
    value ν v ![0,0] ![0,Y] = green ν v Y := by
  rw [value_pair h hη _ _ hy.symm,covariance,ite_eq_left rfl,sub_zero,green]

theorem invariant (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hQ : Q.transpose * Q = 1) (Y : Point 2) :
    green ν v (Q.mulVec Y) = green ν v Y := by
  by_cases hy : Y = 0
  · rw [hy,Matrix.mulVec_zero]
  have hq : Q.mulVec Y ≠ 0 := (map_ne_zero_iff (rotationPointEquiv Q hQ)
    (rotationPointEquiv Q hQ).injective).mpr hy
  have hi : Function.Injective ![(0 : Point 2),Y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy,Ne.symm hy]
  rw [← origin h hη hq,← origin h hη hy,← rotate h hη hQ _ hi]
  congr 1
  funext i
  fin_cases i <;> simp

def length (Y : Point 2) : ℝ := ‖(WithLp.toLp 2 Y : EuclideanSpace ℝ (Fin 3))‖

theorem length_sq (Y : Point 2) : length Y ^ 2 = ∑ i, (Y i)^2 := by
  simp [length,EuclideanSpace.norm_sq_eq]

theorem length_pos {Y : Point 2} (hy : Y ≠ 0) : 0 < length Y := by
  apply norm_pos_iff.mpr
  exact fun he => hy (congrArg WithLp.ofLp he)

theorem axis (Y : Point 2) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 ∧
      Q.mulVec Y = Pair.axisPoint (length Y) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 Y
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ‖x‖
  let T := (Submodule.span ℝ ({x-y} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ.reflection
  have ht : T x = y := Submodule.reflection_sub (by simp [y])
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let U := T.toMatrix B.toBasis B.toBasis
  refine ⟨U,(T.toMatrix_mem_unitaryGroup B B).1,?_⟩
  have hz (z : EuclideanSpace ℝ (Fin 3)) : ⇑(B.toBasis.repr z) = z.ofLp :=
    funext (B.coe_toBasis_repr_apply z)
  have he := LinearMap.toMatrix_mulVec_repr B.toBasis B.toBasis T.toLinearEquiv.toLinearMap x
  rw [hz,hz] at he
  change U.mulVec Y = (T x).ofLp at he
  rw [ht] at he
  exact he

theorem radial (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (Y : Point 2) :
    green ν v Y = green ν v (Pair.axisPoint (length Y)) := by
  obtain ⟨Q,hQ,he⟩ := axis Y
  rw [← he,invariant h hη hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end

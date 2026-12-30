module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Kernel
import Mathlib.MeasureTheory.Integral.Pi

/-! The projected Euclidean words with strictly separated positive times
are the Wightman vectors with the product Laplace kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Recovery.Plane (space vacuum vacuum_ae project Realization)
open Equator.Loop.Time
open UniqueCFT (OrderedTest)
open UniqueCFT.GNS.Spectrum.Wick (physics damping pointWave pointLaplace wordLaplace shiftWord)
open scoped Topology

variable {m : ℕ}

/-- The complex tensor test of a real ordered word. -/
def wordTest (u : OrderedTest m) : Test 2 m :=
  SchwartzMap.productTensor fun i => JointField.complexify (u.f i)

theorem wordTest_apply (u : OrderedTest m) (y : Config 2 m) :
    wordTest u y = ∏ i, (u.f i (y i) : ℂ) :=
  SchwartzMap.productTensor_apply _ _

theorem wave_lifted (x p : Point 2) :
    Complex.exp (Complex.I * ∑ j, (p j : ℂ) * lifted 0 x j) = pointWave x p := by
  rw [pointWave,damping,← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [Fin.sum_univ_three,Fin.sum_univ_two]
  simp [lifted]
  linear_combination ((p 0 : ℂ) * x 0) * Complex.I_mul_I

theorem laplace_product (u : OrderedTest m) (p : Config 2 m) :
    laplace (wordTest u) 0 p = wordLaplace u p := by
  unfold wordLaplace pointLaplace laplace
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [wordTest_apply,Finset.mul_sum,Complex.exp_sum,Finset.prod_mul_distrib,mul_comm]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => wave_lifted (x i) (p i))

private theorem physics_empty (u : OrderedTest 0) (p : Config 2 0) :
    physics (wordTest u) p = wordLaplace u p := by
  rw [physics_integral]
  unfold wordLaplace pointLaplace
  rw [← integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [wordTest_apply]

private theorem sample_empty {Q : FieldLaw 2} (hQ : FirstZero.RegularLaw Q)
    (l : Fin 0 → Fin 2) (u : OrderedTest 0) :
    project Q (sampleWord hQ l u) = vacuum Q := by
  have h : sampleWord hQ l u = (vacuum Q).val := by
    apply Lp.ext
    refine (sampleWord_ae hQ l u).trans (EventuallyEq.trans (.of_forall fun w => ?_) (vacuum_ae Q).symm)
    simp [wordValue]
  rw [h]
  exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (vacuum Q).property)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (T : Traces hM.1) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto
      (fun n => T.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))

include hI

/-- Match an ordered word with a representative in joint test space. -/
theorem ordered_projection (l : Fin m → Fin 2) (u : OrderedTest m) :
    ∃ χ : Test 2 m, (∀ p ∈ Momenta m, physics χ p = wordLaplace u p) ∧
      I (joint hr had hw l χ) = project Q (sampleWord (FirstZero.cluster_regular hν hS hp hQ) l u) := by
  let hreg := FirstZero.cluster_regular hν hS hp hQ
  induction m with
  | zero =>
    refine ⟨wordTest u,fun p _ => physics_empty u p,?_⟩
    rw [sample_empty,wordTest,joint_product,JointField.wordVector,List.ofFn_zero]
    exact tendsto_nhds_unique (hI []) tendsto_const_nhds
  | succ m ih =>
    obtain ⟨s,D,hs,v,hf,h⟩ := ordered_split u
    obtain ⟨φ,hφ,hv'⟩ := ih (Fin.tail l) v
    obtain ⟨χ,hχ,hx⟩ := insert_factor r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI
      (Fin.tail l) φ D (sampleWord_future hreg (Fin.tail l) v) hv'
      (sampleWord_shift hreg (Fin.tail l) v hν hS ha hl hs)
      (wordValue_four hreg (Fin.tail l) (shiftWord hs v)) (l 0) (u.compact 0) hf
      (sampleWord_succ hreg v l u hs h)
    rw [Fin.cons_self_tail] at hx
    refine ⟨χ,fun p hp' => ?_,hx⟩
    rw [hχ p hp',ordered_laplace u hs v h,hφ _ (Momenta.tail hp')]

/-- The projected word has its Laplace kernel on the spectral cone. -/
theorem euclidean_vector (l : Fin m → Fin 2) (u : OrderedTest m) :
    ∃ v : E, Carries hr had hw l (laplace (wordTest u) 0) v ∧
      I v = project Q (sampleWord (FirstZero.cluster_regular hν hS hp hQ) l u) := by
  obtain ⟨χ,hχ,hx⟩ := ordered_projection r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI l u
  exact ⟨_,⟨χ,rfl,fun p hp => (hχ p hp).trans (laplace_product u p).symm⟩,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

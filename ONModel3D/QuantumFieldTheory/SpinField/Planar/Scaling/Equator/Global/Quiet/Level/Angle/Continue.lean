module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Range

/-! For a short angular interval, which may depend on the word, the
boost orbit of its Euclidean vector continues to the projections of its
rotations. The rotations are taken on the law before projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (lorentzBoost)
open Recovery.Plane (space futureSpace vacuum project Realization)
open Recovery.Plane.Embedding (pull)
open Equator.Loop.Time
open UniqueCFT (OrderedTest)
open scoped Topology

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

/-- A common analytic boost orbit for an ordered word and its nearby rotations. -/
theorem word_continuation (hrot : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {m : ℕ} (l : Fin m → Fin 2) (u : OrderedTest m) :
    let X := sampleWord (FirstZero.cluster_regular hν hS hp hQ) l u
    ∃ α > 0, ∃ F : ℂ → E,
      DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < α} ∧ ContinuousOn F (strip α) ∧
      I (F 0) = project Q X ∧
      (∀ θ ∈ Icc 0 α, pull (hrot θ) X ∈ futureSpace Q ∧
        I (F (θ * Complex.I)) = project Q (pull (hrot θ) X)) ∧
      (∀ t : ℝ, ∀ z ∈ strip α, F (t+z) = lorentzBoost hr had hw hM.2.2.2.1 t (F z)) := by
  intro X
  obtain ⟨α,hα,ho⟩ := exists_angles u
  obtain ⟨K,hK,hg⟩ := word_chamber ho
  obtain ⟨F,hd,hc,hF⟩ := exists_strip hr had hw l hK hg
  have hW := hM.2.2.2.1
  refine ⟨α,hα,F,hd,hc,?_,?_,?_⟩
  · obtain ⟨v,hv',hx⟩ := euclidean_vector r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI l u
    have h₀ : (0 : ℂ) ∈ strip α := by simpa [strip] using hα.le
    exact (congrArg I ((hF _ h₀).unique hr had hw hW hv' fun _ _ => rfl)).trans hx
  · intro θ hθ
    let h := ho θ hθ
    obtain ⟨v,hv',hx⟩ := euclidean_vector r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI l h.turn
    have ht' : (θ : ℂ)*Complex.I ∈ strip α := by simpa [strip] using hθ
    have hv'' := (hF _ ht').unique hr had hw hW hv' fun p _ => h.kernel p
    rw [show pull (hrot θ) X =
      sampleWord (FirstZero.cluster_regular hν hS hp hQ) l h.turn from (h.sample _ _ _).symm]
    exact ⟨sampleWord_future ..,(congrArg I hv'').trans hx⟩
  · intro t z hz
    have hz' : (t:ℂ)+z ∈ strip α := by simpa [strip] using hz
    exact (hF _ hz').unique hr had hw hW ((hF z hz).boost hr had hw hW t)
      fun p _ => (laplace_boost (wordTest u) t z p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

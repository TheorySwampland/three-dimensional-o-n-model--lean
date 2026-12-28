module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Kelvin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Result

/-! Joint spacetime transformations of every finite observation of
a single cluster law. The overlap estimate is applied before the
Kelvin change of variables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision NonGaussian MeasureTheory
open QFTInfra.WightmanAxiom Transformation ConformalFieldTheory

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ η : ℝ}

/-- A regular law and its own reconstruction suffice for the
similarity clause. The inversion clause uses full compact moments. -/
theorem conformal_law (hm : FirstZero.RegularLaw Q) (hr : Reconstructs Q M W)
    (hs : Scales Q Δ) (hc : Conformal K Δ) (hk : RepresentsCompactMoments Q K) :
    Stress.ConformalLaw Q Δ := by
  intro n f hf
  refine ⟨?_, Vector.inversion hm hc (fun k l u hu => (hk k l u hu).2) f hf⟩
  intro A b r hA hpos
  let s : Spacing := ⟨r, hpos⟩
  let T := Similarity.test A hA b s Δ
  refine ⟨fun i => T (f i), ?_, fun i => Similarity.test_apply A hA b s Δ (f i)⟩
  have hF : Measurable (fun ω : Field 2 => fun i => ω (f i)) :=
    Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable
  have hT : Continuous (fun ω : Field 2 => ω.comp T) := (T.precomp ℝ).continuous
  have he := congrArg (fun ρ : FieldLaw 2 => ρ.toMeasure.map (fun ω i => ω (f i)))
    (Similarity.law_of_scales hm hr hs A hA b s)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hF hT.measurable] at he
  exact he.symm

theorem Growth.scales_of_conformal (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : Conformal (Magnetic.kernel Q) Δ) : Scales Q Δ := by
  apply hg.scales hν hS hp hQ
  intro n l x hx r
  simpa only [Matrix.one_mulVec, add_zero] using!
    (hc n l x hx).1 1 0 r.val (by simp) r.property

theorem Growth.allOrders (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : Conformal (Magnetic.kernel Q) Δ) :
    Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) Δ := by
  have hs := hg.scales_of_conformal hν hS hp hQ hc
  have hu := hg.unit hν hS hp hQ
  have hd := normalized_scales hs hu
  obtain ⟨hm, ho, _⟩ := normalized_regular hν hS hp hQ hu
  obtain ⟨M, W, hr, hk⟩ := normalized_reconstruction hν hS hp hQ hu
  have hM := hg.normalized_moments hν hS hp hQ hs
  have hK := normalized_conformal hc
  exact ⟨conformal_law hm hr hd hK hM, hd, ho, M, normalizedKernel Q, hr.1, hk, hK,
    normalized_twoPoint hν hS hp hQ hu hs, fun _ _ _ => rfl, hM⟩

theorem Growth.allOrders_of_tested (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ)
    (hw : ∀ n, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2, Ward.Tested Q Δ l) :
    Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) Δ := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  exact hg.allOrders hν hS hp hQ (Ward.of_tested hr hk ha hs (cluster_orthogonal hν hS hQ) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

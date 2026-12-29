module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Euclidean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Chart

/-! Removing every cutoff in a physical Euclidean amplitude gives the separated spatial kernel integral. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Collision
open Collision (State)
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction
open Critical.Rotation (Plane)
open Recovery.Plane (Realization space vacuum)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Equator.Loop.Time
open scoped ContDiff Topology BigOperators

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {z : Spacing → Spacing}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {q : ℝ} {k : ℕ}

theorem amplitude_clip_limit
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hQ₀ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : Reconstructs Q M W)
    (hq : 0 < q) (h₂ : q < 2) (hy₁ : 0 < line Q 1)
    (hd : ∀ s > (0 : ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (l : Fin k → Fin 2) {y : Config 2 k} (hy : y ∈ orderedPositiveTimeRegion 2 k)
    {ψ : Fin k → Plane → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψc : ∀ i, HasCompactSupport (ψ i))
    (hn : ∀ i x, 0 ≤ ψ i x) {Y : Fin k → space Q} {X : Fin k → Field 2 → ℝ}
    (hY : ∀ i, Tendsto (fun n => Color.fieldLeg hm.1 (l i) (slabTest n (hψ i) (hψc i)))
      atTop (𝓝 (Y i).val))
    (hX : ∀ i, ⇑(Y i).val =ᵐ[Q.toMeasure] fun w => (X i w : ℂ))
    (hx : ∀ i, Measurable[zeroRecord] (X i))
    (c : ℕ → Fin k → ℝ) (hc : ∀ n i, 0 < c n i)
    (hc' : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => Probe.amplitude (clock r hν hS ha hl hQ₀ hu hv ht he) (vacuum Q)
      (fun i => (Probe.trim Q (hx i) (hc n i)).multiplier) (wickRotate y)) atTop
      (𝓝 (∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) *
        ((∏ i, ψ i (x i) : ℝ) : ℂ))) := by
  have hmono : StrictMono (fun i => y i 0) := fun i j hij => (hy i).2 j hij
  have hclip := separated_moment_clip_variable hν hS ha hl hp hQ hm hq h₂ hy₁ hd l
    hmono hψ hψc hn hY hX c hc hc'
  have hcplx := (Complex.continuous_ofReal.tendsto _).comp hclip
  simp only [Probe.spatialAt,← Complex.ofReal_mul,integral_complex_ofReal]
  refine hcplx.congr fun n => ?_
  exact (Transfer.amplitude_wickRotate r hν hS ha hl hQ₀ hu hv ht he
    (fun i => Probe.trim Q (hx i) (hc n i)) hy).symm

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ρ] in
theorem spatial_integral_swap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (l : Fin k → Fin 2) (y : Config 2 k) (φ : (Fin k → Plane) → ℝ) :
    (∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) *
      (φ (fun i => Transfer.swap (x i)) : ℂ)) =
    ∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) * (φ x : ℂ) := by
  let A := MeasurableEquiv.piCongrRight
    (fun _ : Fin k => Transfer.swap.toHomeomorph.toMeasurableEquiv)
  have hA : MeasurePreserving A volume volume :=
    volume_preserving_pi (fun _ => Transfer.swap_preserving)
  let F (x : Fin k → Plane) : ℂ :=
    (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) * (φ x : ℂ)
  rw [← hA.integral_comp A.measurableEmbedding F]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change _ = (Equator.Magnetic.kernel Q k l (Probe.spatialAt y (fun i => Transfer.swap (x i))) : ℂ) *
    (φ (fun i => Transfer.swap (x i)) : ℂ)
  have he : Equator.Magnetic.kernel Q k l (Probe.spatialAt y (fun i => Transfer.swap (x i))) =
      Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) := by
    change Equator.Magnetic.kernel Q k l (fun i => Reading.event.symm (y i 0,Transfer.swap (x i))) = _
    simpa only [Probe.spatialAt,Probe.points,Reading.event.apply_symm_apply] using
      Transfer.kernel_swap hν hS hp hQ l (Probe.spatialAt y x)
  rw [he]

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ρ] in
theorem spatial_integral_chartBump (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (l : Fin k → Fin 2) (y : Config 2 k) (n : ℕ) (v : Fin k → Plane) :
    (∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) *
      ((∏ i, Transfer.chartBump n (v i) (x i) : ℝ) : ℂ)) =
    ∫ x : Fin k → Plane, (Equator.Magnetic.kernel Q k l (Probe.spatialAt y x) : ℂ) *
      ((∏ i, Trace.bump n (v i) (x i) : ℝ) : ℂ) := by
  simpa only [Transfer.chartBump,Function.comp_apply] using
    spatial_integral_swap hν hS hp hQ l y (fun x => ∏ i, Trace.bump n (v i) (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord
end

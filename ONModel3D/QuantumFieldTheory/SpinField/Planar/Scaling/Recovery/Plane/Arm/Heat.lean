module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
import Mathlib.Tactic.Positivity

/-! Every finite true-angle table supported in a fixed physical window
has a magnetic image after any strictly positive heat time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat

open Critical Scaling Filter MeasureTheory StatisticalMechanics Set
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Ultra (vector act operator operator_vector norm_vector)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization face project)
open Recovery.Cell (Row read information information_eq)
open Recovery.Block.Distance (local_record)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Transport (embed)
open Recovery.Strong.Mesh (field)
open UniqueCFT.Entropy.Kosaki (complexVector)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

private theorem face_record : information planeSet = face := information_eq _

include hν hS ha hl hn hu ht he in
/-- The positive-time transfer of bounded finite tables on any bounded
window belongs to the coupled whole-plane magnetic representation. -/
theorem whole_of_readings (b : ℕ → Reading) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D)
    {s : ℝ} (hs : 0 < s) :
    operator U (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) (Plane.count t s))
      (vector U (Reading.latticeSeq ν b)) ∈
      LinearMap.range (Embedding.whole r hν hS ha hl hn hu).toLinearMap := by
  let m := Plane.count t s
  let X (i : ℕ) := movedValue (b i) (2*m i)
  have hXm (i : ℕ) : Measurable (X i) := moved_measurable _ _
  have hXb (i : ℕ) (σ : SpinConfiguration 2) : |X i σ| ≤ 1 := moved_bound _ _ _
  have hX (i : ℕ) : MemLp (X i) 2 ν.toMeasure := unit_mem (hXm i) (hXb i)
  obtain ⟨E,hE,hsep,hloc⟩ := heated_window hs (Embedding.duration ht he hs) hD hu b hfit
  let A (i : ℕ) := location (a i) ⁻¹' E
  have hA : Recovery.Block.Unit.Moving E a A := hE.moving ha
  obtain ⟨c,hc⟩ := Recovery.Block.generates E μ
  have hOne := hA.prediction hν hS ha hl hn hc (plane_near a) hsep
  let f := act (Plane.wholePower (Plane.step hν) (Plane.step_norm hν) m) (Reading.latticeSeq ν b)
  let J := Embedding.whole r hν hS ha hl hn hu
  rw [operator_vector]
  change vector U f ∈ Set.range J
  have hJ : IsClosed (Set.range J) := J.isometry.isClosedEmbedding.isClosed_range
  rw [← hJ.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let d := (ε^2/32)^2
  have hd : 0 < d := by positivity
  obtain ⟨j,hj,hjm⟩ := ((hOne d hd).and (local_record hS z hc hA.contains)).exists
  let C (i : ℕ) := coefficient ν c j (field S z (a i)) (X i)
  have hC (i : ℕ) (k : Row j) : |C i k| ≤ 1 := coefficient_bound (hXb i) k
  let Z (i : ℕ) := C i ∘ read c j ∘ field S z (a i)
  have hZ (i : ℕ) : MemLp (Z i) 2 ν.toMeasure :=
    unit_mem ((measurable_of_finite (C i)).comp
      ((Recovery.Cell.measurable_read c j).comp (r.measurable i))) (fun _ => hC i _)
  let u (i : ℕ) := complexVector ((hZ i).toLp (Z i))
  have hUb (i : ℕ) : ‖u i‖ ≤ 1 := by
    change ‖complexVector ((hZ i).toLp (Z i))‖ ≤ 1
    rw [complexVector_norm]
    exact unit_norm (hZ i) (fun _ => hC i _)
  let g := predicted ν u 1 hUb
  obtain ⟨w,hw⟩ := row_limit r hu hc j C hC (fun i => (hZ i).coeFn_toLp)
  have hw' : Tendsto (fun i => Embedding.pull (r.mesh i) (u i)) U
      (𝓝 (Embedding.pull r.field (complexVector w))) := by
    simp only [u,Embedding.pull_complexVector]
    exact ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp hw
  have hg : vector U g = J (project μ (complexVector w)) :=
    prediction_vector r hν hS ha hl hn hu u 1 hUb hw'
  have hdist : ∀ᶠ i in U, ‖(f-g).val i‖ ≤ ε/2 := by
    filter_upwards [hj.filter_mono hu,hjm.filter_mono hu,hloc] with i hji hjmi hli
    have hXi : Measurable[information (A i)] (X i) :=
      Recovery.Cell.measurable_local (hXm i) hli
    have he' := signed_error (r.measurable i) hjmi hji hXi (hXb i)
    change (∫ σ, ((ν.toMeasure[X i | information planeSet]) σ -
        (ν.toMeasure[Z i | information planeSet]) σ)^2 ∂ν.toMeasure) ≤ 8*Real.sqrt d at he'
    rw [face_record,← predict_dist_sq ν (hX i) (hZ i),predict_moved hν (b i) (m i) (hX i)] at he'
    change ‖(f-g).val i‖^2 ≤ 8 * Real.sqrt d at he'
    rw [show Real.sqrt d = ε^2/32 from Real.sqrt_sq (by positivity)] at he'
    have hε' : ‖(f-g).val i‖^2 ≤ (ε/2)^2 := by linarith
    simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (half_pos hε).le] using sq_le_sq.mp hε'
  refine ⟨vector U g,⟨project μ (complexVector w),hg.symm⟩,?_⟩
  rw [dist_eq_norm,← map_sub]
  exact (le_of_tendsto (norm_vector U (f-g)) hdist).trans_lt (half_lt_self hε)

include ht he in
/-- The positive heat translate of bounded finite true-angle readings
lies in the physical magnetic image on any refinement of the mesh filter. -/
theorem of_mesh (b : ℕ → Reading) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {s : ℝ} (hs : 0 < s) :
    (Plane.clock hν t).evolution V ((s:ℂ)*Complex.I) (vector V (Reading.waveSeq b)) ∈
      LinearMap.range (Embedding.physical r hν hS ha hl hn hu hv).toLinearMap := by
  obtain ⟨x,hx⟩ := whole_of_readings r hν hS ha hl hn hu ht he b hD hfit hs
  refine ⟨x,?_⟩
  rw [← Reading.embed_latticeSeq hν hv,
    Plane.clock_embed hν hv (ht.mono_left hu) hs]
  exact congrArg (Plane.embed hν hv) hx

include ht he in
/-- In particular the same magnetic image is obtained in the nested
ultraproduct of finite physical waves. -/
theorem of_readings {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (b : ℕ → Reading) {D : Set ℂ} (hD : Bornology.IsBounded D)
    (hfit : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∈ D)
    {s : ℝ} (hs : 0 < s) :
    (Plane.clock hν t).evolution (Plane.nested U W) ((s:ℂ)*Complex.I)
      (vector (Plane.nested U W) (Reading.waveSeq b)) ∈
      LinearMap.range (Embedding.physical r hν hS ha hl hn hu (Plane.nested_le U hW)).toLinearMap :=
  of_mesh r hν hS ha hl hn hu ht he b hD hfit (Plane.nested_le U hW) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat
end

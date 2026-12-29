module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Weak.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading

/-! The weak limit of a reading determines its magnetic component in
the physical ultraproduct. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Embedding (insert lattice physical realVector)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

omit [IsProbabilityMeasure ρ] in
private theorem insert_reading (b : ℕ → Reading) (i : ℕ) :
    insert (r.mesh i) face_le ((Reading.latticeSeq ν b).val i) =
      complexVector (pullReading (r.mesh i) (b i)) := by
  let f := pullReading (r.mesh i) (b i)
  let u := ((Reading.latticeSeq ν b).val i).val
  apply Lp.ext
  change ⇑(Recovery.Plane.Embedding.pull (r.mesh i) u) =ᵐ[ρ] ⇑(complexVector f)
  exact ((Lp.coeFn_compMeasurePreserving u (r.mesh i)).trans
    ((r.mesh i).quasiMeasurePreserving.ae_eq_comp ((b i).lattice_ae ν))).trans
    (((Complex.ofRealCLM.coeFn_compLp' f).trans
    ((pullReading_ae (r.mesh i) (b i)).mono fun ξ h => congrArg Complex.ofReal h)).symm)

include hν hS ha hl hn hu hv in
private theorem weak_inner_real (b : ℕ → Reading) {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hw : ∀ y : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
        U (𝓝 (inner ℝ y x)))
    (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    ⟪physical r hν hS ha hl hn hu hv (realVector y hy),
      Light.Ultra.vector V (Reading.waveSeq b)⟫ =
    ⟪realVector y hy, realVector x hx⟫ := by
  let X (i : ℕ) := insert (r.mesh i) face_le ((lattice r (realVector y hy)).val i)
  let Y (i : ℕ) := insert (r.mesh i) face_le ((Reading.latticeSeq ν b).val i)
  let c := Recovery.Plane.Embedding.pull r.field (realVector y hy).val
  have hs : Tendsto X U (𝓝 c) :=
    (Recovery.Plane.Embedding.lattice_limit r hν hS ha hl hn (realVector y hy)).mono_left hu
  have hY (i : ℕ) : ‖Y i‖ ≤ 1 := by
    change ‖insert (r.mesh i) face_le ((b i).lattice ν)‖ ≤ 1
    rw [LinearIsometry.norm_map]
    exact (b i).norm_lattice_le_one ν
  have he : Tendsto (fun i => ⟪X i - c, Y i⟫) U (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hY i))
  have hc : Tendsto (fun i => ⟪c, Y i⟫) U (𝓝 ⟪realVector y hy, realVector x hx⟫) := by
    change Tendsto (fun i => ⟪Recovery.Plane.Embedding.pull r.field (complexVector y), Y i⟫)
      U (𝓝 ⟪complexVector y, complexVector x⟫)
    have hY' (i : ℕ) : Y i = complexVector (pullReading (r.mesh i) (b i)) :=
      insert_reading r b i
    simp only [Recovery.Plane.Embedding.pull_complexVector, hY', complexVector_inner]
    exact (Complex.continuous_ofReal.tendsto _).comp (hw y)
  have hpair : Tendsto (fun i => ⟪X i, Y i⟫) U (𝓝 ⟪realVector y hy, realVector x hx⟫) := by
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using he.add hc
  rw [← Reading.embed_latticeSeq hν hv b]
  change ⟪Light.Plane.embed hν hv (Light.Ultra.vector U (lattice r (realVector y hy))),
    Light.Plane.embed hν hv (Light.Ultra.vector U (Reading.latticeSeq ν b))⟫ = _
  rw [LinearIsometry.inner_map_map]
  apply tendsto_nhds_unique (Light.Ultra.inner_vector U _ _)
  simpa only [X, Y, LinearIsometry.inner_map_map] using hpair

include hν hS ha hl hn hu hv in
/-- The same real weak limit identifies the overlap of the finite reading
with every physical magnetic vector. -/
theorem weak (b : ℕ → Reading) :
    ∃ (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) ∧
      (∀ y : space μ, ⟪physical r hν hS ha hl hn hu hv y,
        Light.Ultra.vector V (Reading.waveSeq b)⟫ = ⟪y, realVector x hx⟫) ∧
      ∀ y : Lp ℝ 2 μ.toMeasure,
        Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
          U (𝓝 (inner ℝ y x)) := by
  obtain ⟨x, hx, hb, hw⟩ := weak_limit r hν hS ha hl hn hu b
  refine ⟨x, hx, hb, ?_, hw⟩
  intro y
  let A := (innerSL ℂ (Light.Ultra.vector V (Reading.waveSeq b))).comp
    (physical r hν hS ha hl hn hu hv).toContinuousLinearMap
  let B := innerSL ℂ (realVector x hx)
  have h (u : Lp ℝ 2 μ.toMeasure) (hu' : u ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
      A (realVector u hu') = B (realVector u hu') := by
    have he := weak_inner_real r hν hS ha hl hn hu hv b hx hw u hu'
    change ⟪Light.Ultra.vector V (Reading.waveSeq b),
      physical r hν hS ha hl hn hu hv (realVector u hu')⟫ = ⟪realVector x hx, realVector u hu'⟫
    rw [← inner_conj_symm (Light.Ultra.vector V (Reading.waveSeq b)) _, he]
    exact inner_conj_symm (𝕜 := ℂ) (realVector x hx) (realVector u hu')
  have hy := ext_unit A B (fun u hu' _ => h u hu') y
  change ⟪Light.Ultra.vector V (Reading.waveSeq b), physical r hν hS ha hl hn hu hv y⟫ =
    ⟪realVector x hx, y⟫ at hy
  rw [← inner_conj_symm (physical r hν hS ha hl hn hu hv y) _, hy]
  exact inner_conj_symm (𝕜 := ℂ) y (realVector x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Action
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading

/-! A coupled mean-square limit of digit readings lies in the time-zero
record and gives a physical vector in the plane realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Critical Filter MeasureTheory Recovery.Strong
open Scaling.Equator.Loop.Time Scaling.Equator.Loop.Time.Light
open NonGaussian (betaChi)
open Scaling.Equator.Plane (block)
open Recovery.Plane (Realization face face_le)
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Transport (embed record pulled_le)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem measurable_digit_reading {s : Finset Equator.Plane.Bit} (f : Pattern s → ℝ) :
    Measurable[face] (f ∘ Entry.observe s) := by
  refine (measurable_of_countable f).comp (Measurable.of_comap_le ?_)
  rw [Entry.observe_comap]
  exact Equator.Plane.Bridge.Bits.table_plane s

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {s : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Mesh.field S z (s i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing s) (hlim : Tendsto (fun i => law ν S z (s i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hV : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (s i).val = (Real.exp (t i))⁻¹)

include r hS ha hlim hμ he in
theorem diagonalTable_realize (A : Sites) (k : ℕ → ℕ)
    (f : ∀ i, Pattern (block (k i) (A i)) → ℝ) (hb : ∀ i w, |f i w| ≤ 1)
    {F : Field 2 → ℝ} (hF : MemLp F 2 μ.toMeasure)
    (hs : Square ρ (fun i x => f i (Entry.observe (block (k i) (A i)) (π i x))) (F ∘ G)) :
    ∃ x : Light.Plane.Hilbert hν hV (ht.mono_left hU),
      (diagonalTable A k f hb).read V (Ultra.vector V Wave.state) =
        Light.Plane.realize hν hV (ht.mono_left hU) x := by
  let Z (i : ℕ) := f i ∘ Entry.observe (block (k i) (A i))
  have hm (i : ℕ) : Measurable[face] (Z i) := measurable_digit_reading (f i)
  have hZ (i : ℕ) : MemLp (Z i) 2 ν.toMeasure :=
    MemLp.of_bound ((hm i).mono face_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hb i _))
  let u (i : ℕ) := embed (r.mesh i) ((hZ i).toLp (Z i))
  let x := hF.toLp F
  have hu₀ (i : ℕ) : ⇑(u i) =ᵐ[ρ] Z i ∘ π i :=
    Recovery.Plane.Transport.embedded (r.mesh i) (hZ i).coeFn_toLp
  have hu : Tendsto u atTop (𝓝 (embed r.field x)) :=
    (Recovery.Plane.Transport.tendsto_iff hu₀
      (Recovery.Plane.Transport.embedded r.field hF.coeFn_toLp)).mpr hs
  have hf (i : ℕ) : (record ρ (pulled_le (r.mesh i) face_le)).starProjection (u i) = u i := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨Z i ∘ π i,((hm i).comp (comap_measurable _)).stronglyMeasurable,hu₀ i⟩
  have hp := r.germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) (r.plane hν hS ha hlim hμ) hu
  have hp' : Tendsto u atTop (𝓝 (embed r.field ((record μ.toMeasure zeroRecord_le).starProjection x))) :=
    hp.congr hf
  have hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
    have hxEq := (embed r.field).injective (tendsto_nhds_unique hu hp')
    rw [hxEq]
    exact (record μ.toMeasure zeroRecord_le).starProjection_apply_mem x
  let v := Recovery.Plane.Embedding.realVector x hx
  have hcomplex : Tendsto (fun i => complexVector (u i)) atTop
      (𝓝 (complexVector (embed r.field x))) :=
    ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp hu
  let a := readingAt A k f hb
  have hread : Tendsto (fun i => Recovery.Plane.Embedding.insert (r.mesh i) face_le
      ((Reading.latticeSeq ν a).val i)) atTop (𝓝 (Recovery.Plane.Embedding.pull r.field v.val)) := by
    change Tendsto _ atTop (𝓝 (Recovery.Plane.Embedding.pull r.field (complexVector x)))
    rw [Recovery.Plane.Embedding.pull_complexVector]
    refine hcomplex.congr fun i => ?_
    change complexVector (embed (r.mesh i) ((hZ i).toLp (Z i))) =
      Recovery.Plane.Embedding.pull (r.mesh i) ((a i).lattice ν).val
    rw [← Recovery.Plane.Embedding.pull_complexVector]
    apply congrArg (Recovery.Plane.Embedding.pull (r.mesh i))
    apply Lp.ext
    exact ((Complex.ofRealCLM.coeFn_compLp' ((hZ i).toLp (Z i))).trans
      ((hZ i).coeFn_toLp.fun_comp Complex.ofRealCLM)).trans ((a i).lattice_ae ν).symm
  have hv := Recovery.Plane.Embedding.equal_vector r hU hread
    (Recovery.Plane.Embedding.lattice_limit r hν hS ha hlim hμ v)
  refine ⟨Recovery.Plane.Embedding.j r hν hS ha hlim hμ hU hV ht he v,?_⟩
  rw [diagonalTable_wave,← Reading.embed_latticeSeq hν hV, hv, Recovery.Plane.Embedding.j_realize]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.ReadingLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance

/-! Finite magnetic readings and heat words on the common coupling.
The row-by-row pullback places both sequences in one complex L²,
where their inner product converges before the plane projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Recovery.Plane (space vacuum)
open Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

open StatisticalMechanics.PhaseDiagram
open Recovery.Strong
open Equator.Rigid.Special.Axis
open Scalar.Ambient
open Lift (Steps Cut)
open Ultra
open scoped InnerProductSpace

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading} (hf : Matched ρ π G t T f)

def row (b : ℕ → Band) (d : ℕ → Reading) : sections (family b) :=
  ⟨fun i => (d i).lattice (XY.freeState (b i)),1,fun i => (d i).norm_lattice_le_one _⟩

private theorem lattice_cut (β : Band) (d : Reading) :
    cut β d (unitVector β) = d.lattice (XY.freeState β) := by
  let E := lpMeas ℂ ℂ Recovery.Plane.face 2 (XY.freeState β).toMeasure
  have he : multiply β d (unitVector β).val = (d.lattice (XY.freeState β)).val := by
    apply Lp.ext
    filter_upwards [multiply_ae β d (unitVector β).val,
      d.lattice_ae (XY.freeState β),
      UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face (XY.freeState β).toMeasure]
      with σ h₁ h₂ h₃
    change (unitVector β).val σ = _ at h₃
    rw [h₁,h₂,h₃,mul_one]
  change E.orthogonalProjectionOnto (multiply β d (unitVector β).val) = _
  rw [he,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem row_vector (d : ℕ → Reading) :
    Magnetic.op V d (vector V (state b)) = embed b hv (vector U (row b d)) := by
  rw [← embed_vacuum b hv,Magnetic.op,embed_cut,operator_vector]
  apply congrArg (embed b hv)
  apply vector_eq
  exact .of_forall fun n => lattice_cut (b n) (d n)

omit [IsProbabilityMeasure ρ] in
private theorem lifted_limit {ι : Type*} {l : Filter ι} {x : ι → Lp ℂ 2 ρ}
    {y : Lp ℂ 2 ρ} {X : ι → Ξ → ℝ} {Y : Ξ → ℝ}
    (hx : ∀ i, ⇑(x i) =ᵐ[ρ] fun ξ => (X i ξ : ℂ))
    (hy : ⇑y =ᵐ[ρ] fun ξ => (Y ξ : ℂ))
    (hxy : Tendsto (fun i => ∫ ξ, (X i ξ - Y ξ)^2 ∂ρ) l (𝓝 0)) :
    Tendsto x l (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hd (i) : dist (x i) y ^ 2 = ∫ ξ, (X i ξ - Y ξ)^2 ∂ρ :=
    Recovery.Plane.Embedding.Local.cost (hx i) hy
  simp_rw [← hd] at hxy
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hxy.sqrt

abbrev pull {E : Type*} [MeasurableSpace E] {μ : Measure E} {p : Ξ → E}
    (hp : MeasurePreserving p ρ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℂ p hp

omit [IsProbabilityMeasure ρ] in
theorem row_limit (d : ℕ → Reading) (x : space Q) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[Q.toMeasure] fun ω => (X ω : ℂ))
    (hd : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0)) :
    Tendsto (fun n => pull (r.mesh n) ((row b d).val n).val) U (𝓝 (pull r.field x.val)) := by
  refine lifted_limit (X := fun n => (d n).value ∘ π n) (Y := X ∘ G) ?_ ?_ hd
  · intro n
    exact (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
      ((r.mesh n).quasiMeasurePreserving.ae_eq_comp ((d n).lattice_ae (XY.freeState (b n))))
  exact (Lp.coeFn_compMeasurePreserving _ r.field).trans
    (r.field.quasiMeasurePreserving.ae_eq_comp hx)

include h he hf hu ht in
theorem word_limit (hQ : Q ∈ Reheat.family S) (l : Steps) (hl : Lift.Positive l) :
    Tendsto (fun n => pull (r.mesh n) (profile t f n (b n) l)) U
      (𝓝 (pull r.field (Carrier.word hS hQ T l))) := by
  refine lifted_limit (X := fun n => record t f n l 0 ∘ π n) (Y := Lift.observe T l 0 ∘ G)
    ?_ ?_ ((record_limit r hS h ht he T hf l hl).square.limit.mono_left hu)
  · intro n
    exact (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
      ((r.mesh n).quasiMeasurePreserving.ae_eq_comp (profile_ae t f n (b n) l))
  exact (Lp.coeFn_compMeasurePreserving _ r.field).trans
    (r.field.quasiMeasurePreserving.ae_eq_comp (Carrier.word_ae hS hQ T l))

variable (d : ℕ → Reading) (x : space Q) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[Q.toMeasure] fun ω => (X ω : ℂ))
    (hd : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0))

include r hx hd hv

omit [IsProbabilityMeasure ρ] in
theorem row_norm :
    ‖Magnetic.op V d (vector V (state b))‖ = ‖x‖ := by
  rw [row_vector hv,LinearIsometry.norm_map]
  have ht' := (row_limit r d x hx hd).norm
  simp only [LinearIsometry.norm_map] at ht'
  exact tendsto_nhds_unique (norm_vector U (row b d)) ht'

include h hf hu ht he in
theorem row_chain (hQ : Q ∈ Reheat.family S) (l : Steps) (hl : Lift.Positive l) :
    ⟪Magnetic.op V d (vector V (state b)), embed b hv (vector U (chain b t f l))⟫_ℂ =
      ⟪x.val,Carrier.word hS hQ T l⟫_ℂ := by
  rw [row_vector hv,LinearIsometry.inner_map_map]
  have hp := (row_limit r d x hx hd).inner (𝕜 := ℂ) (word_limit r hS h hu ht he T hf hQ l hl)
  simp only [LinearIsometry.inner_map_map] at hp
  refine tendsto_nhds_unique (inner_vector U (row b d) (chain b t f l)) (hp.congr fun n => ?_)
  rw [chain_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end

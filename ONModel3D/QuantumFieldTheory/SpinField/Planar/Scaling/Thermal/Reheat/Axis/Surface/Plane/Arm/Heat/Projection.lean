module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Bound

/-! Real predictions on the plane converge after coupling. The
magnetic reading law identifies their thermal ultraproduct vectors
by approximation on a single sequence of true-angle tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Loop.Time Equator.Loop.Time.Light
open Planar.Recovery.Plane (space face face_le)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Transport (pulled_le)
open Planar.Recovery.Plane.Embedding (subspace realVector)
open Planar.Recovery.Plane.Arm.Heat (predict movedValue)
open Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Ultra
open Light.Plane (nested nested_le)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)

open Planar.Recovery.Plane
open scoped RealInnerProductSpace

theorem predict_moved (β : Band) (b : Reading) (m : ℕ)
    (hX : MemLp (movedValue b (2*m)) 2 (XY.freeState β).toMeasure) :
    predict (XY.freeState β) (complexVector (hX.toLp _)) = (step β ^ m) (b.lattice (XY.freeState β)) := by
  rw [level]
  apply congrArg (subspace (XY.freeState β).toMeasure face_le).orthogonalProjectionOnto
  apply Lp.ext
  have hb := (b.lattice_ae (XY.freeState β))
  have hshift := shift_preserves β (Pi.single 0 ((2*m : ℕ) : ℤ))
  refine ((Complex.ofRealCLM.coeFn_compLp' (hX.toLp _)).trans
    (hX.coeFn_toLp.fun_comp Complex.ofRealCLM)).trans ?_
  exact ((timeTranslate_ae β ((2*m : ℕ) : ℤ) (b.lattice (XY.freeState β)).val).trans
    (hshift.quasiMeasurePreserving.ae_eq_comp hb)).symm

def predicted (β : ℕ → Band) (u : ∀ i, Lp ℝ 2 (XY.freeState (β i)).toMeasure)
    (hb : ∀ i, ‖complexVector (u i)‖ ≤ 1) : sections (family β) :=
  ⟨fun i => predict (XY.freeState (β i)) (complexVector (u i)),1,fun i =>
    ((subspace (XY.freeState (β i)).toMeasure face_le).norm_starProjection_apply_le _).trans (hb i)⟩

set_option maxHeartbeats 800000 in
include r hS hβ hu in
private theorem face_tendsto (u : ∀ i, Lp ℝ 2 (XY.freeState (β i)).toMeasure)
    {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun i => Transport.embed (r.mesh i) (u i)) U (𝓝 (Transport.embed r.field x))) :
    Tendsto (fun i => (Transport.record ρ (pulled_le (r.mesh i) face_le)).starProjection
      (Transport.embed (r.mesh i) (u i))) U
      (𝓝 (Transport.embed r.field ((Transport.record μ.toMeasure zeroRecord_le).starProjection x))) := by
  let D (i : ℕ) := Transport.record ρ (pulled_le (r.mesh i) face_le)
  have hg := Opening.germ_limit (J := ⟨zeroRecord,zeroRecord_le⟩) r
    (Opening.plane r hS hβ (Guard.corner Current.bounded_twist))
    (u := fun _ => Transport.embed r.field x) (x := x) tendsto_const_nhds
  have h₀ : Tendsto (fun i => (D i).starProjection (Transport.embed r.field x)) U
      (𝓝 (Transport.embed r.field ((Transport.record μ.toMeasure zeroRecord_le).starProjection x))) :=
    hg.mono_left hu
  apply tendsto_of_tendsto_of_dist h₀
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (tendsto_iff_dist_tendsto_zero.mp hx)
  change dist ((D i).starProjection (Transport.embed r.field x))
    ((D i).starProjection (Transport.embed (r.mesh i) (u i))) ≤ _
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact ((D i).norm_starProjection_apply_le _).trans_eq (norm_sub_rev _ _)

set_option maxHeartbeats 950000 in
include r hS hβ l in
theorem prediction_vector (u : ∀ i, Lp ℝ 2 (XY.freeState (β i)).toMeasure)
    (hb : ∀ i, ‖complexVector (u i)‖ ≤ 1)
    (hunit : ∀ i, ∀ᵐ σ ∂(XY.freeState (β i)).toMeasure, |u i σ| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure}
    (hx : Tendsto (fun i => Transport.embed (r.mesh i) (u i)) U (𝓝 (Transport.embed r.field x))) :
    embed β v₀ (vector U (predicted β u hb)) ∈ Set.range ((P).comp J) := by
  let y := (Transport.record μ.toMeasure zeroRecord_le).starProjection x
  have hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    (Transport.record μ.toMeasure zeroRecord_le).starProjection_apply_mem _
  let D (i : ℕ) := Transport.record ρ (pulled_le (r.mesh i) face_le)
  let g (i : ℕ) := (D i).starProjection (Transport.embed (r.mesh i) (u i))
  have hg : Tendsto g U (𝓝 (Transport.embed r.field y)) := face_tendsto r hS hβ hu u hx
  have hyn : ∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ 1 := by
    refine Footprint.Exterior.bounded r.field (U := (U : Filter ℕ)) zero_le_one (f := g) (.of_forall fun i => ?_) ?_
    · refine Contact.bounded_projection (pulled_le (r.mesh i) face_le) ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving (u i) (r.mesh i),
        (r.mesh i).quasiMeasurePreserving.ae (hunit i)] with ξ he hb'
      rw [show Transport.embed (r.mesh i) (u i) ξ = _ from he]
      exact hb'
    intro z
    rw [← (Transport.embed r.field).inner_map_map z y]
    exact tendsto_const_nhds.inner hg
  obtain ⟨d,hd⟩ := Opening.reading r hS hβ y hy hyn
  have he : ⇑(realVector y hy).val =ᵐ[μ.toMeasure] fun φ => (y φ : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp' y
  have ht' := hd.limit.mono_left hu
  refine ⟨realVector y hy,?_⟩
  change P (J (realVector y hy)) = _
  rw [← l.represented_along d _ he ht',row_vector v₀ d]
  apply congrArg (embed β v₀)
  let a₀ := row β d
  let a₁ := predicted β u hb
  have h₀ : Tendsto (fun i => pull (r.mesh i) (a₀.val i).val) U
      (𝓝 (pull r.field (realVector y hy).val)) := Arm.row_limit r d _ he ht'
  have h₁ : Tendsto (fun i => pull (r.mesh i) (a₁.val i).val) U
      (𝓝 (pull r.field (realVector y hy).val)) := by
    change Tendsto (fun i => Embedding.insert (r.mesh i) face_le (a₁.val i)) U
      (𝓝 (Embedding.pull r.field (complexVector y)))
    have hgp (i) : Embedding.insert (r.mesh i) face_le (a₁.val i) = complexVector (g i) := by
      change Embedding.insert (r.mesh i) face_le
        (predict (XY.freeState (β i)) (complexVector (u i))) = _
      rw [predict,← Embedding.sample_own (r.mesh i) face_le,Embedding.sampled,
        Embedding.pull_complexVector,Embedding.projection_real]
    simp only [hgp,Embedding.pull_complexVector]
    exact ((Complex.ofRealCLM.compLpL 2 ρ).continuous.tendsto _).comp hg
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  have hs := h₀.dist h₁
  rw [dist_self] at hs
  refine tendsto_nhds_unique (norm_vector U (a₀-a₁)) (hs.congr fun i => ?_)
  rw [(pull (r.mesh i)).dist_map,dist_eq_norm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat
end

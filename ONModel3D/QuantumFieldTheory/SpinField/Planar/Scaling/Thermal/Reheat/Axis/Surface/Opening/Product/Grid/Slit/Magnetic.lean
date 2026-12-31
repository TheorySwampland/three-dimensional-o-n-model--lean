module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Compare

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Approximate the limiting zero-time record by positive-time cylinders before shrinking the inner bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Contact.Outer.Multiply.Grid.Slit
open Equator.Arm.Opening.Guard (Flat Column spot)
open Planar.Stress.Fixed.Gap.Report (Test)
open scoped Topology

open Equator.Loop.Time.Lower.Contact (squareUnion)
open Planar.Recovery.Plane (face_le)
open Recovery.Plane.Footprint.Exterior (scaled)
open Opening.Exterior.Positive (approximate lattice_support)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Hole.Reduce (view prediction_gap)
open Recovery.Plane.Transport (embed embedded project_sample pulled_le)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (projection_dist_le)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ β μ π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)

include r hS hR in
/-- The limit of strongly convergent time-zero readings lies in the
time-zero magnetic record. -/
theorem magnetic_zeroRecord {f : ℕ → SpinConfiguration 2 → ℝ} {u : Field 2 → ℝ}
    (hf : ∀ i, Measurable[Recovery.Plane.face] (f i)) (hM : ∀ i, MemLp (f i) 2 (XY.freeState (β i)).toMeasure)
    (hu : MemLp u 2 μ.toMeasure) (hSq : Square ρ (fun i => f i ∘ π i) (u ∘ G)) :
    hu.toLp u ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
  let v (i : ℕ) := (hSq.varying i).toLp _
  have hv (i : ℕ) : ⇑(v i) =ᵐ[ρ] f i ∘ π i := (hSq.varying i).coeFn_toLp
  have ht := (Recovery.Plane.Transport.tendsto_iff hv (embedded r.field hu.coeFn_toLp)).mpr hSq
  have hproj (i : ℕ) :
      (Recovery.Plane.Transport.record ρ (pulled_le (r.mesh i) face_le)).starProjection (v i) = v i := by
    have hp := project_sample (r.mesh i) face_le (hv i) (hM i)
    rw [condExp_of_stronglyMeasurable face_le (hf i).stronglyMeasurable
      ((hM i).integrable (by norm_num))] at hp
    exact Lp.ext (hp.trans (hv i).symm)
  have hlim := Opening.germ_limit r (J := ⟨zeroRecord,zeroRecord_le⟩) (Opening.plane r hS hR (Guard.corner Planar.Current.bounded_twist)) ht
  have hlim' : Tendsto v atTop
      (𝓝 (embed r.field ((Recovery.Plane.Transport.record μ.toMeasure zeroRecord_le).starProjection (hu.toLp u)))) := by
    simpa only [hproj] using hlim
  have he := (embed r.field).injective (tendsto_nhds_unique hlim' ht)
  exact (Recovery.Plane.Transport.record μ.toMeasure zeroRecord_le).starProjection_eq_self_iff.mp he

include r hS hR in
/-- A strongly convergent unit-bounded time-zero signal has vanishing
squared forecast gain when the inner bands of the grid are added. -/
theorem magnetic_gap {C : Fin 2 → Finset ℝ} {T : Finset ℂ} {b ε : ℝ}
    (hface : AvoidsFaces C T b) (hε : 0 < ε)
    {f : ℕ → SpinConfiguration 2 → ℝ} {u : Field 2 → ℝ}
    (hf : ∀ i, Measurable[Recovery.Plane.face] (f i)) (hB : ∀ i σ, |f i σ| ≤ 1)
    (hu : MemLp u 2 μ.toMeasure) (hSq : Square ρ (fun i => f i ∘ π i) (u ∘ G)) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ J P : Finset Site,
      (↑J : Set Site) ⊆ sites (a i) (closure (squareUnion T b))ᶜ →
      (↑P : Set Site) ⊆ sites (a i) (closure (squareUnion T b) ∩ band C w) →
      Recovery.Plane.Seam.gap (XY.freeState (β i)) J (P : Set Site) (f i) ≤ ε := by
  let δ := Real.sqrt ε/8
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
  have hM (i : ℕ) : MemLp (f i) 2 (XY.freeState (β i)).toMeasure :=
    MemLp.of_bound ((hf i).mono face_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hB i σ))
  let x := hu.toLp u
  have hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    magnetic_zeroRecord r hS hR hf hM hu hSq
  obtain ⟨Y,hY,K,hK,hplus,hread,hxY⟩ := approximate hS ⟨β,a,z,hR⟩ x hx hδ
  obtain ⟨M,hMpos,hbound⟩ := hY.bounded
  obtain ⟨s,hs,_,_,hsupport⟩ := lattice_support hS z hR.fine hK hplus hread
  let fY (i : ℕ) := Y ∘ field S (fun _ => z i) (a i)
  let v (i : ℕ) := (hSq.varying i).toLp _
  let vY (i : ℕ) := ((r.square hY).varying i).toLp _
  let y := (hY.memLp μ.toMeasure).toLp Y
  have hv (i : ℕ) : ⇑(v i) =ᵐ[ρ] f i ∘ π i := (hSq.varying i).coeFn_toLp
  have hvY (i : ℕ) : ⇑(vY i) =ᵐ[ρ] fY i ∘ π i := ((r.square hY).varying i).coeFn_toLp
  have ht : Tendsto v atTop (𝓝 (embed r.field x)) :=
    (Recovery.Plane.Transport.tendsto_iff hv (embedded r.field hu.coeFn_toLp)).mpr hSq
  have htY : Tendsto vY atTop (𝓝 (embed r.field y)) :=
    (Recovery.Plane.Transport.tendsto_iff hvY
      (embedded r.field (hY.memLp μ.toMeasure).coeFn_toLp)).mpr (r.square hY)
  have hgap := square_gap (Guard.corner Planar.Current.bounded_twist) (Guard.thin Planar.Current.bounded_twist) hR.fine hR.mass hface hs (sq_pos_of_pos (div_pos hδ hMpos))
  filter_upwards [hgap] with w hw
  filter_upwards [hw,hsupport,Metric.tendsto_nhds.mp ht _ hδ,Metric.tendsto_nhds.mp htY _ hδ]
    with i hi hiK hvx hvy
  intro J P hJ hP
  obtain ⟨K₀,_,hKpos,hdep⟩ := hiK
  let A : Set Site := (J : Set Site) ∪ (P : Set Site)
  let B : Set Site := J
  let Q := (view (r.mesh i) A).starProjection
  let R := (view (r.mesh i) B).starProjection
  have hF : Test (fY i) M := ⟨hY.continuous.measurable.comp (r.measurable i),
    fun σ => by rw [← Real.norm_eq_abs]; exact hbound _⟩
  have hYgap : dist (Q (vY i)) (R (vY i)) ≤ δ :=
    scaled (r.mesh i) hMpos hδ hF hdep (hvY i)
      (hi J K₀ P hJ hP hKpos).2
  have hxy : dist (embed r.field x) (embed r.field y) ≤ δ := by
    rw [(embed r.field).dist_map,dist_eq_norm]
    exact hxY
  have hnear : dist (v i) (vY i) ≤ 3*δ := by
    have h₁ := dist_triangle (v i) (embed r.field x) (vY i)
    have h₂ := dist_triangle (embed r.field x) (embed r.field y) (vY i)
    rw [dist_comm (embed r.field y)] at h₂
    linarith only [h₁,h₂,hxy,hvx,hvy]
  have hreadgap : dist (Q (v i)) (R (v i)) ≤ Real.sqrt ε := by
    have hQ := (projection_dist_le (view (r.mesh i) A) (v i) (vY i)).trans hnear
    have hR : dist (R (vY i)) (R (v i)) ≤ 3*δ :=
      (projection_dist_le (view (r.mesh i) B) (vY i) (v i)).trans
        ((dist_comm (vY i) (v i)).trans_le hnear)
    have h₁ := dist_triangle (Q (v i)) (Q (vY i)) (R (v i))
    have h₂ := dist_triangle (Q (vY i)) (R (vY i)) (R (v i))
    change dist (Q (v i)) (Q (vY i)) ≤ 3*δ at hQ
    dsimp only [δ] at *
    linarith only [hQ,hR,h₁,h₂,hYgap,Real.sqrt_nonneg ε]
  change (∫ σ, ((XY.freeState (β i)).toMeasure[f i | Recovery.Cell.information A] σ -
    (XY.freeState (β i)).toMeasure[f i | Recovery.Cell.information B] σ)^2 ∂(XY.freeState (β i)).toMeasure) ≤ ε
  rw [← prediction_gap (r.mesh i) (hM i) (hv i) A B,← Real.sq_sqrt hε.le]
  exact (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr hreadgap

include r hS hR in
/-- A finite family of signals shares the same eventual width and mesh
bounds, uniformly over the finite readings. -/
theorem magnetic_gap_family {I : Type*} [Fintype I]
    {C : Fin 2 → Finset ℝ} {T : Finset ℂ} {b ε : ℝ}
    (hface : AvoidsFaces C T b) (hε : 0 < ε)
    {f : I → ℕ → SpinConfiguration 2 → ℝ} {u : I → Field 2 → ℝ}
    (hf : ∀ k i, Measurable[Recovery.Plane.face] (f k i)) (hB : ∀ k i σ, |f k i σ| ≤ 1)
    (hu : ∀ k, MemLp (u k) 2 μ.toMeasure)
    (hSq : ∀ k, Square ρ (fun i => f k i ∘ π i) (u k ∘ G)) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ J P : Finset Site,
      (↑J : Set Site) ⊆ sites (a i) (closure (squareUnion T b))ᶜ →
      (↑P : Set Site) ⊆ sites (a i) (closure (squareUnion T b) ∩ band C w) →
      ∀ k, Recovery.Plane.Seam.gap (XY.freeState (β i)) J (P : Set Site) (f k i) ≤ ε := by
  filter_upwards [eventually_all.mpr fun k =>
    magnetic_gap r hS hR hface hε (hf k) (hB k) (hu k) (hSq k)] with w hw
  filter_upwards [eventually_all.mpr hw] with i hi
  exact fun J P hJ hP k => hi k J P hJ hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit
end

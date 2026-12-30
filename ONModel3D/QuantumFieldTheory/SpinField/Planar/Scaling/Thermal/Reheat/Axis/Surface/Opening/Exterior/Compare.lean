module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Scale

/-! Compare limits of observations by testing the two forecasts
against positive-time cylinders on the common probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery Planar.Recovery.Plane
open Planar.Recovery.Plane.Transport
open Planar.Recovery.Plane.Hole.Reduce (view radius)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hQ : Reheat.Realization S b a z μ)
    (hface : Opening.Transports ρ b μ π G (fun _ => face) zeroRecord)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Planar.Stress.Fixed.Gap.Report (Test)

abbrev observations (r : Surface.Realization ρ b μ π G (fun i => Strong.Mesh.field S (fun _ => z i) (a i)))
    (U : Ultrafilter ℕ) (A : ℕ → Set Site) : Submodule ℝ (Lp ℝ 2 μ.toMeasure) :=
  Footprint.Exterior.Weak.limits (embed r.field) U (fun i => view (r.mesh i) (A i))

omit [IsProbabilityMeasure ρ] in
theorem view_mono {i : ℕ} {A B : Set Site} (h : A ⊆ B) :
    view (r.mesh i) A ≤ view (r.mesh i) B := by
  refine lpMeas_mono _ (MeasurableSpace.comap_mono ?_)
  rw [Cell.information_eq,Cell.information_eq]
  exact CenterPlane.observed_mono h

omit [IsProbabilityMeasure ρ] in
theorem observations_mono {A B : ℕ → Set Site} (h : ∀ᶠ i in U, A i ⊆ B i) :
    observations r U A ≤ observations r U B :=
  Footprint.Exterior.Weak.limits_mono _ _ _ (h.mono fun _ hi => view_mono r hi)

include hface hu in
theorem plane {A : ℕ → Set Site} (h : ∀ᶠ i in U, ∀ x ∈ A i, x 0 = 0) :
    observations r U A ≤ record μ.toMeasure zeroRecord_le := by
  rintro y ⟨f,C,hb,hf,hw⟩
  refine Recovery.Plane.Contact.weak (P := record μ.toMeasure zeroRecord_le)
    (Q := fun n => record ρ (pulled_le (r.mesh n) face_le))
    (Opening.germ_limit r (J := ⟨zeroRecord,zeroRecord_le⟩) hface)
    (k := id) (tendsto_id.mono_left hu) hb ?_ hw
  filter_upwards [h,hf] with i hi hfi
  refine lpMeas_mono ρ (MeasurableSpace.comap_mono
    (show Cell.information (A i) ≤ face from ?_)) hfi
  rw [Cell.information_eq]
  exact CenterPlane.observed_mono (fun _ hx => hi _ hx)

variable {ι : Type} (D : ℕ → Set Site) (B A : ι → ℕ → Set Site)

include hS hQ hface hu

/-- Localize weak readings by comparing the conditional forecasts of
compact cylinders at strictly positive time. -/
theorem compare (hd : ∀ i, ∀ x ∈ D i, x 0 = 0)
    (hb : ∀ j i, ∀ x ∈ B j i, x 0 = 0)
    (ha' : ∀ j i, D i ⊆ A j i)
    (hgap : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ j,
      ∀ᶠ i in atTop, ∀ K : Finset Site, K ⊆ box (N * radius a i) →
        (∀ y ∈ K, s ≤ (a i).val * (y 0 : ℝ)) →
        ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
          (∫ σ, ((XY.freeState (b i)).toMeasure[F | Cell.information (A j i)] σ -
            (XY.freeState (b i)).toMeasure[F | Cell.information (B j i)] σ)^2 ∂(XY.freeState (b i)).toMeasure) ≤ ε) :
    observations r U D ≤ (⨆ j, observations r U (B j)).topologicalClosure := by
  let smaller (j : ι) (i : ℕ) := view (r.mesh i) (B j i)
  let larger (j : ι) (i : ℕ) := view (r.mesh i) (A j i)
  refine Footprint.Exterior.Weak.capture (embed r.field) U (fun i => view (r.mesh i) (D i))
    (record μ.toMeasure zeroRecord_le) smaller larger
    (isClosed_aestronglyMeasurable zeroRecord_le)
    (plane r hface hu (.of_forall hd))
    (fun j => plane r hface hu (.of_forall (hb j)))
    (fun j => .of_forall fun i => view_mono r (ha' j i)) ?_
  intro x hx
  apply Footprint.Exterior.Weak.test (embed r.field) U smaller larger x
  intro ε hε
  obtain ⟨Y,hY,K,hK,hplus,hread,hxY⟩ := Positive.approximate hS ⟨b,a,z,hQ⟩ x hx (half_pos hε)
  obtain ⟨C,hC,hbound⟩ := hY.bounded
  obtain ⟨s,hs,N,hN,hbox⟩ := Positive.lattice_support hS z hQ.fine hK hplus hread
  obtain ⟨j,hj⟩ := hgap N hN s hs _ (sq_pos_of_pos (div_pos hε hC))
  let F (i : ℕ) := Y ∘ Strong.Mesh.field S (fun _ => z i) (a i)
  let u (i : ℕ) := ((r.square hY).varying i).toLp _
  have he (i : ℕ) : ⇑(u i) =ᵐ[ρ] F i ∘ π i := ((r.square hY).varying i).coeFn_toLp
  let y := (hY.memLp μ.toMeasure).toLp Y
  have ht : Tendsto u atTop (𝓝 (embed r.field y)) :=
    (Recovery.Plane.Transport.tendsto_iff he (embedded r.field (hY.memLp μ.toMeasure).coeFn_toLp)).mpr
      (r.square hY)
  refine ⟨u,j,?_⟩
  apply Filter.Eventually.filter_mono hu
  filter_upwards [hbox,hj,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hi' hui
  obtain ⟨P,hP,hpos,hdep⟩ := hi
  refine ⟨(dist_triangle _ (embed r.field y) _).trans ?_,?_⟩
  · rw [(embed r.field).dist_map,dist_eq_norm x y,dist_comm]
    exact (add_le_add hxY hui.le).trans_eq (add_halves ε)
  · have hf : Test (F i) C := ⟨hY.continuous.measurable.comp (r.measurable i),
      fun σ => by rw [← Real.norm_eq_abs]; exact hbound _⟩
    exact Footprint.Exterior.scaled (r.mesh i) hC hε hf hdep (he i) (hi' P hP hpos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior
end

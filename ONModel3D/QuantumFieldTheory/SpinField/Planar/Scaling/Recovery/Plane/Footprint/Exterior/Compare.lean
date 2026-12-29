module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Positive

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open StatisticalMechanics Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Hole.Reduce (view)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Hole.Reduce (radius)
open Stress.Fixed.Gap.Report (Test)
open Strong.Exterior (Cylinder)

variable {ι : Type} (D : ℕ → Set Site) (B A : ι → ℕ → Set Site)

include hν hS ha hl hn hu

/-- Localize weak readings by comparing the conditional forecasts of
compact cylinders at strictly positive time. -/
theorem compare (hd : ∀ i, ∀ x ∈ D i, x 0 = 0)
    (hb : ∀ j i, ∀ x ∈ B j i, x 0 = 0)
    (ha' : ∀ j i, D i ⊆ A j i)
    (hgap : ∀ (N : ℕ), 1 ≤ N → ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε → ∃ j,
      ∀ᶠ i in atTop, ∀ K : Finset Site, K ⊆ box (N * radius a i) →
        (∀ y ∈ K, s ≤ (a i).val * (y 0 : ℝ)) →
        ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
          (∫ σ, (ν.toMeasure[F | Cell.information (A j i)] σ -
            ν.toMeasure[F | Cell.information (B j i)] σ)^2 ∂ν.toMeasure) ≤ ε) :
    observations r U D ≤ (⨆ j, observations r U (B j)).topologicalClosure := by
  let smaller (j : ι) (i : ℕ) := view (r.mesh i) (B j i)
  let larger (j : ι) (i : ℕ) := view (r.mesh i) (A j i)
  refine Weak.capture (embed r.field) U (fun i => view (r.mesh i) (D i))
    (record μ.toMeasure zeroRecord_le) smaller larger
    (isClosed_aestronglyMeasurable zeroRecord_le)
    (plane r hν hS ha hl hn hu (.of_forall hd))
    (fun j => plane r hν hS ha hl hn hu (.of_forall (hb j)))
    (fun j => .of_forall fun i => view_mono r (ha' j i)) ?_
  intro x hx
  apply Weak.test (embed r.field) U smaller larger x
  intro ε hε
  obtain ⟨Y,hY,K,hK,hplus,hread,hxY⟩ := Positive.approximate hν hS ha hl x hx (half_pos hε)
  obtain ⟨C,hC,hbound⟩ := hY.bounded
  obtain ⟨s,hs,N,hN,hbox⟩ := Positive.lattice_support hS z ha hK hplus hread
  obtain ⟨j,hj⟩ := hgap N hN s hs _ (sq_pos_of_pos (div_pos hε hC))
  let F (i : ℕ) := Y ∘ Mesh.field S z (a i)
  let u (i : ℕ) := ((r.square hY).varying i).toLp _
  have he (i : ℕ) : ⇑(u i) =ᵐ[ρ] F i ∘ π i := ((r.square hY).varying i).coeFn_toLp
  let y := (hY.memLp μ.toMeasure).toLp Y
  have ht : Tendsto u atTop (𝓝 (embed r.field y)) :=
    (Transport.tendsto_iff he (embedded r.field (hY.memLp μ.toMeasure).coeFn_toLp)).mpr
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
    exact scaled (r.mesh i) hC hε hf hdep (he i) (hi' P hP hpos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end

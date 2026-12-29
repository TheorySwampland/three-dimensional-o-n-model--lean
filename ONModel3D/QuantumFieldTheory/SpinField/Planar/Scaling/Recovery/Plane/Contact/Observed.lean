module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Event

/-! Jointly sampling magnetic observations in two regions only
requires separate reconstructions of events on each coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical Scaling Filter Set MeasureTheory Transport
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Strong
open Strong.Magnetic (info info_le)
open Cell (information information_le)
open Separation.Transfer (Square)
open Block.Joint (approximate indicator_mem unit_memLp)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hS : IsRawField S) {U V : Set (Point 2)}

abbrev region (a : ℕ → Spacing) (U : Set (Point 2)) (n : ℕ) :=
  information (location (a n) ⁻¹' U)

abbrev observed (a : ℕ → Spacing) (π : ℕ → Ξ → Ω) (U V : Set (Point 2)) (n : ℕ) :=
  ((region a U n).prod (region a V n)).comap (Prod.map (π n) (π n))

theorem observed_le (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (U V : Set (Point 2)) (n : ℕ) : observed a π U V n ≤ mΞ.prod mΞ :=
  pulled_le ((r.mesh n).prod (r.mesh n))
    (sup_le_sup (MeasurableSpace.comap_mono (information_le _))
      (MeasurableSpace.comap_mono (information_le _)))

include r hS

theorem recorded {D : ℕ → MeasurableSpace (Ξ × Ξ)} (hd : ∀ n, D n ≤ mΞ.prod mΞ)
    {p : Ξ × Ξ → Ξ} (h : MeasurePreserving p (ρ.prod ρ) ρ)
    (h' : MeasurePreserving p (diag ρ) ρ)
    (hp : ∀ n, @Measurable _ _ (D n) (region a U n) (π n ∘ p)) :
    @Measurable _ _ (visible (MeasurePreserving.id (both ρ)) hd) (info U) (G ∘ p) := by
  intro s hs
  obtain ⟨W,hw,hW,ht⟩ := approximate hS (fun n => (r.mesh n).measurable)
    r.field.measurable r.field.map_eq r.limit (measurable_const.indicator hs) (indicator_mem s)
  apply mixed_event h h' hd (r.field.measurable (info_le U s hs))
    (W := fun n => W n ∘ π n) (fun n => (hw n).comp (hp n)) (fun n _ => hW n _)

  have heq : (G ⁻¹' s).indicator (fun _ => (1:ℝ)) = s.indicator (fun _ => (1:ℝ)) ∘ G := by
    funext ξ
    by_cases hξ : G ξ ∈ s <;> simp [hξ]
  refine ⟨unit_memLp (measurable_const.indicator (r.field.measurable (info_le U s hs)))
    (indicator_mem _),fun n => unit_memLp
      (((hw n).mono (information_le _) le_rfl).comp (r.mesh n).measurable)
      (fun _ => hW n _),?_⟩
  rw [heq]
  exact ht

theorem observed_pair :
    @Measurable _ _ (visible (MeasurePreserving.id (both ρ)) (observed_le r U V))
      ((info U).prod (info V)) (Prod.map G G) := by
  have hp (n : ℕ) : @Measurable _ _ (observed a π U V n) ((region a U n).prod (region a V n))
      (Prod.map (π n) (π n)) := comap_measurable _
  exact (recorded r hS _ measurePreserving_fst fst_map
    (fun n => measurable_fst.comp (hp n))).prodMk
    (recorded r hS _ measurePreserving_snd snd_map (fun n => measurable_snd.comp (hp n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end

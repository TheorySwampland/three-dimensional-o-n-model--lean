module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Dominated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Local.Union
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Region

/-! Shrink a finite disjoint family of boxes. At each step a single
box is separated from all the remaining boxes. The density comparison
is used only at the initial, fixed positive thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Footprint (ambient completed completed_le le_completed)
open Strong.Magnetic (info info_mono info_le)
open Block.Unit (Rectangular)

open Critical Scaling Filter Set MeasureTheory Transport
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Strong
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hS : IsRawField S) {U V : Set (Point 2)}


theorem combine {M L : ℕ → MeasurableSpace (Field 2)} {P : MeasurableSpace (Field 2)}
    (hm : ∀ n, M n ≤ ambient) (hl : ∀ n, L n ≤ ambient) (hm' : Antitone M) (hl' : Antitone L)
    (hd : @Dominated (Field 2) ambient (@ProbabilityMeasure.toMeasure (Field 2) ambient μ) (M 0) (L 0))
    (hu : (⨅ n, M n) ≤ completed μ P) (hv : (⨅ n, L n) ≤ completed μ P) :
    (⨅ n, M n ⊔ L n) ≤ completed μ P := by
  let _ : MeasurableSpace (Field 2) := ambient
  intro s hs
  obtain ⟨t,ht,he⟩ := project_event hm hl hm' hl' hd hs
  obtain ⟨⟨w,hw,hw'⟩,_⟩ := (sup_le hu hv) _ ht
  have hle : (⨅ n, M n ⊔ L n) ≤ ambient := iInf_le_of_le 0 (sup_le (hm 0) (hl 0))
  exact ⟨⟨w,hw,he.trans hw'⟩,hle s hs⟩

variable {I : Type} {W : I → ℕ → Set (Point 2)}

def part (W : I → ℕ → Set (Point 2)) (s : Finset I) (n : ℕ) :=
  ⋃ i ∈ s, W i n

theorem closure_part (W : I → ℕ → Set (Point 2)) (s : Finset I) (n : ℕ) :
    closure (part W s n) = ⋃ i ∈ s, closure (W i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [part]
  | @insert i s _ ih =>
    unfold part at *
    simp only [Finset.set_biUnion_insert,closure_union,ih]

theorem part_info (hr : ∀ i n, Rectangular (W i n)) (s : Finset I) (n : ℕ) :
    info (part W s n) = ⨆ i ∈ s, info (W i n) := by
  have he : (⋃ i : s, W i n) = part W s n := Set.iUnion_subtype _ _
  rw [← he,Block.Joint.region (fun i : s => (hr i n).open_set)]
  exact iSup_subtype

theorem part_anti (h : ∀ i, Antitone (W i)) (s : Finset I) :
    Antitone (fun n => info (part W s n)) :=
  fun _ _ hu => info_mono (iUnion_mono fun i => iUnion_mono fun _ => h i hu)

include r hS in
theorem separate (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hr : ∀ i n, Rectangular (W i n)) (hw : ∀ i, Antitone (W i))
    (he : Pairwise fun i j => Disjoint (closure (W i 0)) (closure (W j 0)))
    {P : MeasurableSpace (Field 2)} (hp : ∀ i, (⨅ n, info (W i n)) ≤ completed μ P)
    (s : Finset I) :
    (⨅ n, info (part W s n)) ≤ completed μ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine iInf_le_of_le 0 ?_
    simp [part_info hr]
  | @insert i s hi ih =>
    have hsep : Disjoint (closure (W i 0)) (closure (part W s 0)) := by
      rw [closure_part]
      refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj => ?_
      exact he (fun hij => hi (hij.symm ▸ hj))

    have hd := dominated r hS hν ((hr i 0).gap ha hsep)
    refine le_trans (iInf_mono fun n => ?_) (combine
      (M := fun n => info (W i n)) (L := fun n => info (part W s n))
      (fun _ => info_le _) (fun _ => info_le _) (fun _ _ h => info_mono (hw i h))
      (part_anti hw s) hd (hp i) ih)
    rw [part_info hr,part_info hr]
    refine iSup_le fun j => iSup_le fun hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_sup_left
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup (fun _ : j ∈ s => info (W j n)) hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end

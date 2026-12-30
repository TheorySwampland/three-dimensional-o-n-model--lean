module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Germ

/-! The uniform moment bound for separated spin records excludes
a singular component in the joint magnetic law. This lets a finite
union of separated rectangles shrink one region at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Set Recovery Recovery.Plane
open Recovery.Cell (information information_le)
open Recovery.Plane.Transport
open Recovery.Plane.Contact (event event_cost visible_le visible_reached reached both
  preimage_eq diagonal_map diagonal_eq pass_null Dominated part part_anti closure_part
  part_info combine shifted_germ)
open Recovery.Block.Unit (Rectangular)
open Recovery.Plane.Footprint (planeLift patchGerm completed completed_le le_completed)
open Recovery.Plane.Local (rectangle neighborhood)
open Recovery.Strong.Magnetic (info info_mono info_le)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

    (hS : IsRawField S) (ha : Vanishing a) {U V : Set (Point 2)}

include r hS in
theorem dominated
    (hg : Recovery.Block.Distance.Gap (fun n => location (a n) ⁻¹' U)
      (fun n => location (a n) ⁻¹' V)) :
    Dominated μ.toMeasure (info U) (info V) := by
  obtain ⟨M,R,hR⟩ := hg
  obtain ⟨C,hC,hN⟩ := Opening.Block.Compact.uniform_all M
  obtain ⟨_,hK⟩ := hN 1 one_pos
  have hp := UniqueCFT.Entropy.Kosaki.prod_sigma_mono (info_le U) (info_le V)
  intro E he hz
  have hl := observed_pair (U := U) (V := V) r hS
  have hr := hl he
  have he' := hp E he
  have ht := (r.field.prod r.field).measurable he'
  have hw : event (both ρ) ht ∈
      reached (MeasurePreserving.id (both ρ)) (observed_le r U V) :=
    visible_reached _ _ (mem_lpMeas_indicatorConstLp (visible_le _ _) hr _)
  rw [← diagonal_eq he',← preimage_eq (diagonal_map r.field) he']
  refine pass_null (observed_le r U V) hC ?_ ht
    ((preimage_eq (r.field.prod r.field) he').trans hz) hw
  filter_upwards [hR] with n hn T hT s hs
  obtain ⟨⟨K,hk⟩,hmom⟩ := hK (b n) (R n) hn.1 _ _ hn.2.1 hn.2.2
  obtain ⟨t,ht',rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hm := UniqueCFT.Entropy.Kosaki.prod_sigma_mono
    (information_le _) (information_le _) _ ht'
  rw [measureReal_def,measureReal_def,preimage_eq (diagonal_map (r.mesh n)) hm,
    preimage_eq ((r.mesh n).prod (r.mesh n)) hm,diagonal_eq hm]
  exact event_cost (information_le _) (information_le _) hk (hmom K hk).1 hT ht'

section Finite

variable {I : Type} {W : I → ℕ → Set (Point 2)}

include r hS in
theorem separate (ha : Vanishing a)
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

    have hd := dominated r hS ((hr i 0).gap ha hsep)
    refine le_trans (iInf_mono fun n => ?_) (combine
      (M := fun n => info (W i n)) (L := fun n => info (part W s n))
      (fun _ => info_le _) (fun _ => info_le _) (fun _ _ h => info_mono (hw i h))
      (part_anti hw s) hd (hp i) ih)
    rw [part_info hr,part_info hr]
    refine iSup_le fun j => iSup_le fun hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_sup_left
    exact le_sup_of_le_right (le_iSup_of_le j (le_iSup (fun _ : j ∈ s => info (W j n)) hj))

end Finite

variable {I : Type} [Fintype I] {u v : I → ℂ}
    (hre : ∀ b, (u b).re ≤ (v b).re) (him : ∀ b, (u b).im ≤ (v b).im)
    (hd : Pairwise fun b c => Disjoint (rectangle (u b) (v b)) (rectangle (u c) (v c)))

include r hS ha hre him hd

theorem separate_rectangles {P : MeasurableSpace (Field 2)} (hp : P ≤ Footprint.ambient)
    (hr : ∀ i, patchGerm μ (rectangle (u i) (v i)) ≤ P) :
    Separation.Boundary.germ (planeLift '' Local.Union.patch u v) ≤ completed μ P := by
  obtain ⟨N,hsep⟩ := Local.Union.exists_disjoint hre him hd
  let W := fun i n => neighborhood (u i) (v i) (n+N)
  have hi : ∀ i, (⨅ n, info (W i n)) ≤ completed μ P := by
    intro i
    unfold W
    rw [shifted_germ (hre i) (him i) N]
    exact (le_completed ((Separation.Boundary.germ_le zero_lt_one).trans
      (info_le _))).trans ((hr i).trans (le_completed hp))
  have ht := separate r hS ha (W := W)
    (fun i n => Local.neighborhood_rectangular (hre i) (him i) _)
    (fun i _ _ h => Local.neighborhood_antitone _ _ (Nat.add_le_add_right h N))
    (hsep 0) hi Finset.univ
  rw [Local.Union.germ_eq hre him N]
  simpa only [part,W,Finset.mem_univ,iUnion_true] using ht

theorem separate_reading {P : MeasurableSpace (Field 2)} (hp : P ≤ Footprint.ambient)
    (hr : ∀ i, patchGerm μ (rectangle (u i) (v i)) ≤ P) :
    let _ : MeasurableSpace (Field 2) := Footprint.ambient
    lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.Union.patch u v)) 2 μ.toMeasure ≤
      lpMeas ℝ ℝ P 2 μ.toMeasure := by
  let _ : MeasurableSpace (Field 2) := Footprint.ambient
  intro _ x hx
  have hmem := UniqueCFT.Entropy.Kosaki.lpMeas_mono μ.toMeasure
    (separate_rectangles r hS ha hre him hd hp hr) hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (Footprint.Approximation.read_completed ((Lp.memLp x).integrable one_le_two) hp
      (mem_lpMeas_iff_aestronglyMeasurable.mp hmem))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint
end

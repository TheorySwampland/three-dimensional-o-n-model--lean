module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Region.Radius

/-! Decompose the punctured finite domain as a disjoint central part, one collar for each magnetic point, and an outer belt. The two cutoff depths can be chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {g : Sphere} {w : Flow.Family} {p : Hulled} {q : Rooted}
    {i j n K T : ℕ} {x y : Point 2}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

def ring (z : Point 2) (a b : ℝ) : Set (Point 2) :=
  {y | a ≤ radius (y-z) ∧ radius (y-z) < b}

def bulk (F : Frame κ) (N : Tuning κ) (p : Hulled) :=
  {y | (p,y) ∈ F.bulkSet N}

def collar (F : Frame κ) (N : Tuning κ) (q : Rooted) (K : ℕ) :=
  ring q.2.1.1 (inner F N q.2.1 K) (F.pit N q.2.1)

def near (F : Frame κ) (N : Tuning κ) (w : Flow.Family) (K : ℕ) :=
  ⋃ i ∈ pointSet w, collar F N (tipAt w i) K

def far (F : Frame κ) (N : Tuning κ) (g : Sphere) (T : ℕ) :=
  ring g.1 (outer F N g 0) (outer F N g T)

def domain (F : Frame κ) (N : Tuning κ) (p : Hulled) (K T : ℕ) : Set (Point 2) :=
  {y | radius (y-p.2.1) < outer F N p.2 T ∧ ∀ i ∈ pointSet p.1,
    inner F N (tipAt p.1 i).2.1 K ≤ radius (y-(tipAt p.1 i).2.1.1)}

theorem mem_bulk : x ∈ bulk F N p ↔ radius (x-p.2.1) < outer F N p.2 0 ∧
    ∀ i ∈ pointSet p.1,
      F.pit N (tipAt p.1 i).2.1 ≤ radius (x-(tipAt p.1 i).2.1.1) := by
  rw [outer_zero]
  simp only [indexed]
  rfl

theorem at_zero (F : Frame κ) (N : Tuning κ) (p : Hulled) :
    domain F N p 0 0 = bulk F N p := by
  ext x
  simp only [domain,Set.mem_ofPred_eq,mem_bulk,inner_zero]

theorem measurable_ring (z : Point 2) (a b : ℝ) : MeasurableSet (ring z a b) :=
  (measurableSet_le measurable_const
    (measurable_radius.comp (measurable_id'.sub measurable_const))).inter
  (measurableSet_lt (measurable_radius.comp (measurable_id'.sub measurable_const)) measurable_const)

theorem measurable_near (F : Frame κ) (N : Tuning κ) (w : Flow.Family) (K : ℕ) :
    MeasurableSet (near F N w K) :=
  MeasurableSet.biUnion (pointSet w).countable_toSet fun _ _ => measurable_ring ..

theorem measurable_domain (F : Frame κ) (N : Tuning κ) (p : Hulled) (K T : ℕ) :
    MeasurableSet (domain F N p K T) := by
  have he : domain F N p K T = {x | radius (x-p.2.1) < outer F N p.2 T} ∩
      ⋂ i ∈ pointSet p.1,
        {x | inner F N (tipAt p.1 i).2.1 K ≤ radius (x-(tipAt p.1 i).2.1.1)} := by
    ext x
    simp only [domain,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  exact (measurableSet_lt (measurable_radius.comp (measurable_id'.sub measurable_const))
    measurable_const).inter (MeasurableSet.biInter (pointSet p.1).countable_toSet fun _ _ =>
      measurableSet_le measurable_const
        (measurable_radius.comp (measurable_id'.sub measurable_const)))

theorem interior (hf : Fit F) (he : Room.Enclosure F w g) (hi : i ∈ pointSet w)
    (hx : radius (x-(tipAt w i).2.1.1) < F.pit N (tipAt w i).2.1) :
    radius (x-g.1) < outer F N g 0 := by
  apply (Mobius.radius_sub_le x (tipAt w i).2.1.1 g.1).trans_lt
  rw [add_comm]
  exact (add_lt_add_right hx _).trans (pit_inside hf he hi N)

theorem outside_other (hf : Fit F) (he : Room.Proper F w)
    (hi : i ∈ pointSet w) (hj : j ∈ pointSet w) (hne : i ≠ j)
    (hx : radius (x-(tipAt w i).2.1.1) < F.pit N (tipAt w i).2.1) :
    F.pit N (tipAt w j).2.1 ≤ radius (x-(tipAt w j).2.1.1) := by
  by_contra! h
  have ht := Mobius.radius_sub_le (tipAt w i).2.1.1 x (tipAt w j).2.1.1
  rw [Mobius.radius_comm (tipAt w i).2.1.1 x] at ht
  exact (pit_separate hf he hi hj hne N).not_ge (ht.trans (add_le_add hx.le h.le))

theorem collars_disjoint (hf : Fit F) (he : Room.Proper F w)
    (hi : i ∈ pointSet w) (hj : j ∈ pointSet w) (hne : i ≠ j) (N : Tuning κ) (K : ℕ) :
    Disjoint (collar F N (tipAt w i) K) (collar F N (tipAt w j) K) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2.not_ge (outside_other hf he hi hj hne h₁.2)

theorem bulk_near (F : Frame κ) (N : Tuning κ) (p : Hulled) (K : ℕ) :
    Disjoint (bulk F N p) (near F N p.1 K) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp hy
  exact hy.2.not_ge ((mem_bulk.mp hx).2 i hi)

theorem central (hf : Fit F) (he : Room.Enclosure F p.1 p.2)
    (hx : x ∈ bulk F N p ∪ near F N p.1 K) : radius (x-p.2.1) < outer F N p.2 0 := by
  rcases hx with hx | hx
  · exact (mem_bulk.mp hx).1
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  exact interior hf he hi hx.2

theorem central_far (hf : Fit F) (he : Room.Enclosure F p.1 p.2) (N : Tuning κ) (K T : ℕ) :
    Disjoint (bulk F N p ∪ near F N p.1 K) (far F N p.2 T) :=
  Set.disjoint_left.mpr fun _ hx hy => (central hf he hx).not_ge hy.1

theorem partition (hf : Fit F) (he : Room.Enclosure F p.1 p.2) (N : Tuning κ) (K T : ℕ) :
    domain F N p K T = (bulk F N p ∪ near F N p.1 K) ∪ far F N p.2 T := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    rcases lt_or_ge (radius (x-p.2.1)) (outer F N p.2 0) with hz | hz
    · left
      by_cases h : x ∈ bulk F N p
      · exact Or.inl h
      right
      rw [mem_bulk] at h
      obtain ⟨i,hi⟩ := not_forall.mp (fun hc => h ⟨hz,hc⟩)
      obtain ⟨hi,hn⟩ := not_imp.mp hi
      exact Set.mem_iUnion₂.mpr ⟨i,hi,hy i hi,lt_of_not_ge hn⟩
    exact Or.inr ⟨hz,hx⟩
  intro hx
  have h (i : ℕ) : inner F N (tipAt p.1 i).2.1 K ≤ F.pit N (tipAt p.1 i).2.1 :=
    (inner_anti F N _ (Nat.zero_le K)).trans_eq (inner_zero ..)
  rcases hx with hx | hx
  · refine ⟨(central hf he hx).trans_le (outer_mono F N _ (Nat.zero_le T)),fun i hi => ?_⟩
    rcases hx with hx | hx
    · exact (h i).trans ((mem_bulk.mp hx).2 i hi)
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases e : j = i
    · subst j
      exact hx.1
    exact (h i).trans (outside_other hf he.proper hj hi e hx.2)
  exact ⟨hx.2,fun i hi => (h i).trans
    (le_of_not_gt fun h' => (interior hf he hi h').not_ge hx.1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end

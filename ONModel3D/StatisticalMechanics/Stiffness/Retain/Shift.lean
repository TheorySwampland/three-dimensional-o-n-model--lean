module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Statement
import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Move
import ONModel3D.StatisticalMechanics.Stiffness.Color.Law

/-! The obstacle, the blocks, the representatives and the weights move with the
environment under lattice translations. The choice of the representative is
covariant since the lexicographic order is. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Function MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {c a x y : Site} {D K B : Set Site}

/-- The set seen from the site c. -/
def seen (c : Site) (D : Set Site) : Set Site := {x | c + x ∈ D}

theorem seen_reachable (c : Site) (D : Set Site) (x y : Site) :
    (linked (seen c D)).Reachable x y ↔ (linked D).Reachable (c + x) (c + y) := by
  let φ : linked (seen c D) ≃g linked D :=
    { toEquiv := Equiv.addLeft c
      map_rel_iff' := fun {x y} => by
        change (linked D).Adj (c + x) (c + y) ↔ _
        rw [linked_adj, linked_adj]
        simp only [add_assoc, add_right_inj]
        rfl }
  exact φ.reachable_iff.symm

theorem seen_cluster (c : Site) (D : Set Site) (a : Site) :
    cluster (seen c D) a = seen c (cluster D (c + a)) := Set.ext fun y => seen_reachable c D a y

theorem seen_fill (c : Site) (K : Set Site) : fill (seen c K) = seen c (fill K) := by
  ext x
  change (cluster (seen c K)ᶜ x).Finite ↔ (cluster Kᶜ (c + x)).Finite
  have h : cluster (seen c K)ᶜ x = seen c (cluster Kᶜ (c + x)) := seen_cluster c Kᶜ x
  rw [h]
  constructor
  · intro h
    have := h.image fun y => c + y
    rwa [show seen c (cluster Kᶜ (c + x)) = (fun y => c + y) ⁻¹' cluster Kᶜ (c + x) from rfl,
      Set.image_preimage_eq _ (add_left_surjective c)] at this
  · exact fun h => h.preimage (add_right_injective c).injOn

theorem seen_hull (c : Site) (D : Set Site) (a : Site) :
    hull (seen c D) a = seen c (hull D (c + a)) := by
  rw [hull, seen_cluster, seen_fill, hull]

private theorem forall_seen {P : Site → Prop} : (∀ a, P (c + a)) ↔ ∀ a, P a :=
  (Equiv.addLeft c).forall_congr_right

private theorem exists_seen {P : Site → Prop} : (∃ a, P (c + a)) ↔ ∃ a, P a :=
  (Equiv.addLeft c).exists_congr_right

theorem seen_retained (c : Site) (D : Set Site) : retained (seen c D) = seen c (retained D) := by
  ext x
  simp only [retained, seen_hull]
  exact forall_seen (P := fun a => a ∈ D → c + x ∉ hull D a)

theorem seen_block (c : Site) (D : Set Site) (x : Site) :
    block (seen c D) x = seen c (block D (c + x)) := by
  ext y
  simp only [block, seen_hull]
  exact exists_seen (P := fun a => a ∈ D ∧ c + x ∈ hull D a ∧ c + y ∈ hull D a)

theorem seen_outer (c : Site) (B : Set Site) : outer (seen c B) = seen c (outer B) := by
  ext y
  change (c + y ∉ B ∧ ∃ x, c + x ∈ B ∧ _) ↔ c + y ∉ B ∧ ∃ x, x ∈ B ∧ _
  refine and_congr_right fun _ => ?_
  rw [← exists_seen (c := c) (P := fun x => x ∈ B ∧ (linked Set.univ).Adj x (c + y))]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [linked_adj, linked_adj]
  simp only [Set.mem_univ, true_and, add_assoc, add_right_inj]

theorem seen_first (c x : Site) (B : Set Site) : c + first x (seen c B) = first (c + x) B := by
  have hiff (y : Site) : (y ∈ seen c B ∧ ∀ z ∈ seen c B, toLex y ≤ toLex z) ↔
      (c + y ∈ B ∧ ∀ z ∈ B, toLex (c + y) ≤ toLex z) := by
    refine and_congr_right fun _ => ?_
    rw [← forall_seen (c := c) (P := fun z => z ∈ B → toLex (c + y) ≤ toLex z)]
    refine forall_congr' fun z => imp_congr_right fun _ => ?_
    rw [toLex_add, toLex_add]
    exact (add_le_add_iff_left (toLex c)).symm
  by_cases h : ∃ y ∈ B, ∀ z ∈ B, toLex y ≤ toLex z
  · have h' : ∃ y ∈ seen c B, ∀ z ∈ seen c B, toLex y ≤ toLex z := by
      obtain ⟨y, hy⟩ := (exists_seen (c := c)
        (P := fun y => y ∈ B ∧ ∀ z ∈ B, toLex y ≤ toLex z)).mpr h
      exact ⟨y, (hiff y).mpr hy⟩
    rw [first, first, dite_eq_left h, dite_eq_left h']
    have h1 := (hiff _).mp h'.choose_spec
    have h2 := h.choose_spec
    exact toLex.injective (le_antisymm (h1.2 _ h2.1) (h2.2 _ h1.1))
  · have h' : ¬ ∃ y ∈ seen c B, ∀ z ∈ seen c B, toLex y ≤ toLex z :=
      fun ⟨y, hy⟩ => h ⟨c + y, (hiff y).mp hy⟩
    rw [first, first, dite_eq_right h, dite_eq_right h']

theorem seen_agent (c x : Site) (D : Set Site) :
    c + agent (seen c D) x = agent D (c + x) := by
  rw [agent, seen_block, seen_outer, seen_first, agent]

theorem seen_radius (c x : Site) (D : Set Site) : radius (seen c D) x = radius D (c + x) := by
  unfold radius
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, seen_hull]
  rw [← forall_seen (c := c) (P := fun a => a ∈ D → (∃ y ∈ hull D a, dist (c + x) y ≤ 2) →
    ∀ y ∈ hull D a, dist (c + x) y ≤ l)]
  refine forall_congr' fun a => imp_congr_right fun _ => imp_congr ?_ ?_
  · rw [← exists_seen (c := c) (P := fun y => y ∈ hull D (c + a) ∧ dist (c + x) y ≤ 2)]
    simp only [dist_add_left]
    rfl
  · rw [← forall_seen (c := c) (P := fun y => y ∈ hull D (c + a) → dist (c + x) y ≤ l)]
    simp only [dist_add_left]
    rfl

theorem seen_reach (c x : Site) (D : Set Site) : reach (seen c D) x = reach D (c + x) := by
  unfold reach
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, seen_radius]
  rw [← forall_seen (c := c) (P := fun z => dist (c + x) z ≤ (l + 2 : ℕ) → radius D z ≤ l)]
  simp only [dist_add_left]

theorem seen_weight (c : Site) (D : Set Site) (e : LatticeBond) :
    weight (seen c D) e = weight D (c + e.1, e.2) := by rw [weight, seen_reach, weight]

theorem seen_near (c : Site) (L : Set Site) (d : ℕ) : near (seen c L) d = seen c (near L d) := by
  ext x
  change (∃ w, _ ∧ _) ↔ ∃ w, _ ∧ _
  rw [← exists_seen (c := c) (P := fun w => w ∈ L ∧ dist (c + x) w ≤ d)]
  simp only [dist_add_left]
  rfl

theorem magnet_shift (hβ : 0 ≤ β) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x) (s : ℝ) (c x : Site) :
    magnet β s (fun x => a (c + x)) x = magnet β s a (c + x) := by
  have h := Frozen.integral_state_move (Frozen.bond_nonneg hβ ha) (Frozen.site s a) c
    (Frozen.continuous_sign x)
  have hb : Frozen.movedBond c (Frozen.bond β a) = Frozen.bond β fun x => a (c + x) := by
    funext e
    simp only [Frozen.movedBond, Frozen.bond, target, add_assoc]
  rw [hb] at h
  exact h.symm

theorem height_shift (hβ : 0 ≤ β) (v : SpinSpace N) (η : SpinConfiguration N) (c x : Site) :
    height β 0 (amplitude v (shift c η)) x = height β 0 (amplitude v η) (c + x) := by
  have h : amplitude v (shift c η) = fun x => amplitude v η (c + x) := rfl
  have h0 : ∀ x, 0 ≤ amplitude v η x := fun _ => abs_nonneg _
  rw [h, height, height, magnet_shift hβ h0]

/-- The obstacle moves with the pair of environments. -/
theorem obstacle_shift (hβ : 0 ≤ β) (E : Axes N) (t : ℝ) (η ζ : SpinConfiguration N) (c : Site) :
    obstacle β E t (shift c η) (shift c ζ) = seen c (obstacle β E t η ζ) := by
  rw [obstacle, obstacle, ← seen_near]
  congr 1
  ext x
  simp only [low, Set.mem_union, Set.mem_ofPred_eq, height_shift hβ, seen]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end

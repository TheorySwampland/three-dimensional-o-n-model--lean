module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Window

/-! The two concentric windows represent the same clipped potential on
the opposite side. This also evaluates all four pairings across the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (newton)
open Colour (Right Fits Matches Paired)
open scoped Classical ENNReal Topology


variable {D b g : ℕ} {p q y : Space} {a : Bool} {x : Cell}

/-- An allowed centre before reflection. -/
structure Node (D b : ℕ) (p : Space) : Prop where
  norm : ‖p‖ ≤ 3 * D
  below : p 0 ≤ -side b

theorem node_room (hx : x ∈ half D b g) (hy : y ∈ room g x) : Node D b y :=
  ⟨room_norm (mem_filter.mp hx).1 hy, Colour.below hx hy⟩

/-- A continuous, bounded extension of the potential from the left half-space. -/
def potential (b : ℕ) (p y : Space) : ℝ := (max (side b) ‖y - turn p‖)⁻¹

theorem potential_pos (b : ℕ) (p y : Space) : 0 < potential b p y :=
  inv_pos.mpr ((side_pos b).trans_le (le_max_left _ _))

theorem potential_bound (b : ℕ) (p y : Space) : potential b p y ≤ (side b)⁻¹ :=
  inv_anti₀ (side_pos b) (le_max_left _ _)

theorem continuous_potential (b : ℕ) :
    Continuous (fun u : Space × Space => potential b u.1 u.2) :=
  (continuous_const.max (continuous_snd.sub (Capacity.continuous_turn.comp continuous_fst)).norm
    ).inv₀ fun _ => ((side_pos b).trans_le (le_max_left _ _)).ne'

theorem continuous_at_node (b : ℕ) (p : Space) : Continuous (potential b p) :=
  (continuous_const.max (continuous_id.sub (continuous_const (y := turn p))).norm).inv₀
    fun _ => ((side_pos b).trans_le (le_max_left _ _)).ne'

theorem Node.distance (hp : Node D b p) (hy : y 0 ≤ 0) : side b ≤ ‖y - turn p‖ := by
  refine le_trans ?_ (Mass.coord_le _ 0)
  rw [PiLp.sub_apply]
  change side b ≤ |y 0 - -p 0|
  exact le_abs.mpr (.inr (by linarith [hp.below]))

theorem Node.potential_eq (hp : Node D b p) (hy : y 0 ≤ 0) :
    potential b p y = ‖y - turn p‖⁻¹ := by rw [potential, max_eq_right (hp.distance hy)]

theorem Node.right (hp : Node D b p) (a : Bool) : Right (place b a (turn p)) := by
  intro z hz
  have h := (Mass.coord_le (z - turn p) 0).trans (support hz)
  rw [PiLp.sub_apply] at h
  change |z 0 - -p 0| ≤ 6 * radius b at h
  linarith [(abs_le.mp h).1, hp.below, radius_lt b]

theorem Node.left (hp : Node D b p) (hy : y ∈ tsupport (place b a p)) : y 0 < 0 := by
  have h := (Mass.coord_le (y - p) 0).trans (support hy)
  rw [PiLp.sub_apply] at h
  linarith [(abs_le.mp h).2, hp.below, radius_lt b]

theorem Node.disjoint (hp : Node D b p) (hq : Node D b q) (a a' : Bool) :
    Disjoint (tsupport (place b a (turn p))) (tsupport (place b a' q)) :=
  Set.disjoint_left.mpr fun y hy hy' => (hq.left hy').not_ge (hp.right a y hy)

theorem Node.pair (hp : Node D b p) (hq : Node D b q) (a a' : Bool) :
    Hit.pair (place b a' q) (place b a (turn p)) = potential b p q := by
  have h0 : q 0 ≤ 0 := hq.below.trans (neg_nonpos.mpr (side_pos b).le)
  calc
    _ = newton (place b a' q) (turn p) := by
      rw [Hit.pair, newton]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases h : place b a' q y = 0
      · simp [h]
      · have h1 := hq.left (a := a') (y := y) (subset_closure h)
        simp only [exterior a ((radius_lt b).trans_le (hp.distance h1.le)), norm_sub_rev (turn p) y]
    _ = _ := by
      rw [exterior a' (by rw [norm_sub_rev]; exact (radius_lt b).trans_le (hp.distance h0)),
        norm_sub_rev, hp.potential_eq h0]

theorem paired (hp : Node D b p) (hq : Node D b q) :
    Paired D (place b true (turn p)) (place b false (turn p))
      (place b true q) (place b false q) (potential b p q) :=
  ⟨window _ _ ((turn_norm _).trans_le hp.norm), window _ _ ((turn_norm _).trans_le hp.norm),
    window _ _ hq.norm, window _ _ hq.norm, disjoint _ _, disjoint _ _,
    hp.disjoint hq _ _, hp.disjoint hq _ _, hp.disjoint hq _ _, hp.disjoint hq _ _,
    hp.pair hq _ _, hp.pair hq _ _, hp.pair hq _ _, hp.pair hq _ _⟩

theorem Node.fits (hp : Node D b p) (hx : x ∈ half D b g) (a : Bool) :
    Fits g x (place b a (turn p)) (potential b p) := by
  intro y hy
  have h0 := (Colour.below hx hy).trans (neg_nonpos.mpr (side_pos b).le)
  rw [hp.potential_eq h0, exterior a ((radius_lt b).trans_le (hp.distance h0))]

theorem Node.avoids (hp : Node D b p) (hx : x ∈ half D b g) (a : Bool) :
    Disjoint (tsupport (place b a (turn p))) (tsupport (bump g x)) :=
  Set.disjoint_left.mpr fun y hy hy' =>
    ((Colour.below hx (Capacity.tsupport_bump g x hy')).trans_lt
      (neg_lt_zero.mpr (side_pos b))).not_ge (hp.right a y hy)

theorem matches_node {V : Type} [Fintype V] {z : V → Cell} (hp : Node D b p)
    (hz : ∀ v, z v ∈ half D b g) :
    Matches D g z (place b true (turn p)) (place b false (turn p))
      (potential b p) (potential b p) :=
  ⟨window _ _ ((turn_norm _).trans_le hp.norm), window _ _ ((turn_norm _).trans_le hp.norm),
    ⟨disjoint _ _, fun v _ => hp.avoids (hz v) _, fun v _ => hp.avoids (hz v) _⟩,
    continuous_at_node _ _, continuous_at_node _ _, fun y => (potential_pos _ _ y).le,
    fun y => (potential_pos _ _ y).le, fun v => hp.fits (hz v) _, fun v => hp.fits (hz v) _⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end

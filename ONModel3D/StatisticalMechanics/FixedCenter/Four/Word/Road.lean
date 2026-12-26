module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Near

/-! Shifting a primary charge to the original site takes at most four angular edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}

theorem chain_cancel {M : Type} [CommGroup M] (a b x y z w : M) :
    a / b * (x / z * (z / a * ((w / b)⁻¹ * (y / w)⁻¹))) = x / y := by
  rw [← mul_inv_rev, div_mul_div_cancel, ← mul_assoc (x / z), div_mul_div_cancel,
    ← div_eq_mul_inv, div_mul_div_comm, mul_div_cancel, mul_div_cancel]

def road (p : Bool) (i : Side E) : List (Link E × Bool) :=
  if p then [] else
    [((true, Leaf.k i), true), ((true, Leaf.c i), true),
      ((false, Leaf.c i), false), ((false, Leaf.k i), false)]

theorem road_length (p : Bool) (i : Side E) : (road p i).length ≤ 4 := by
  cases p <;> simp [road]

theorem route_road (G : Graph N V E) (p : Bool) (i : Side E) :
    primary G p i * route (graph G) (road p i) = anchor (corner G.u G.v i) 1 := by
  cases p
  · simp only [primary, road, Bool.false_eq_true, ite_false, route_cons, ite_true,
      route_nil, mul_one, anchor, pow_one]
    exact chain_cancel _ _ _ _ _ _
  · simp [primary, road, route_nil]

variable [Fintype E] [DecidableEq V]

theorem bond_active (G : Graph N V E) (i : Side E) (r : Bool) :
    Elevate.Active G {corner G.u G.v i} (incident G (corner G.u G.v i)) (i, r) :=
  ⟨mem_incident G i, fun _ => Finset.mem_singleton_self _⟩

theorem road_active (G : Graph N V E) (p : Bool) (i : Side E)
    {a : Link E × Bool} (ha : a ∈ road p i) :
    Elevate.Active G {corner G.u G.v i} (incident G (corner G.u G.v i)) a.1.2 := by
  cases p
  · simp only [road, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact bond_active G i _
  · simp [road] at ha

theorem primary_lift (G : Graph N V E) (p : Bool) (i : Side E) :
    Lift G {corner G.u G.v i} (incident G (corner G.u G.v i))
      (corner G.u G.v i) 1 (primary G p i) 24 :=
  ⟨incident_cover G _, Finset.mem_singleton_self _, road p i,
    (road_length p i).trans (by decide), fun _ h => road_active G p i h, route_road G p i⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end

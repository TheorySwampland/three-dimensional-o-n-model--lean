module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Ratio
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Region

/-! Each old and replacement amplitude is a product of two radii.
Untouched sides keep both radii and their entire real mesh columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

variable (G : Graph N V E) {x y : World N V E m} {i : Side E}

def vertex (i : Side E) (q : Base N V E) := ‖G.A q.1 (Leaf.corner G.u G.v i) true‖

def center (i : Side E) (q : Base N V E) := ‖q.2 (i.1,true)‖

def radius (s : ℝ) (i : Side E) (q : Snapshot N V E) := G.T q.1 s q.2 true i

def bonds (s : ℝ) (q : Snapshot N V E) :=
  Leaf.strength (G.amp q.1 true) s (G.T q.1 s q.2 true)

theorem vertex_le (i : Side E) (q : Base N V E) : vertex G i q ≤ 1 :=
  Trace.norm_coord_le G.axes.ab _

theorem amp_eq (q : Base N V E) (i : Side E) :
    G.amp q true i = vertex G i q * center i q := by
  rw [Graph.amp, Graph.drift, norm_mul, Complex.norm_conj]
  rfl

theorem bonds_nonneg (hs : 0 < s) (q : Snapshot N V E) (k : Leaf.Bond E) :
    0 ≤ bonds G s q k :=
  Leaf.strength_nonneg (fun _ => norm_nonneg _) hs (fun _ => norm_nonneg _) k

theorem bonds_k (s : ℝ) (q : Snapshot N V E) (i : Side E) :
    bonds G s q (i,true) = vertex G i q.1 * center i q.1 * radius G s i q := by
  rw [bonds, show (i,true) = Leaf.k i from rfl, Leaf.strength_k, amp_eq]
  rfl

theorem bonds_c (s : ℝ) (q : Snapshot N V E) (i : Side E) :
    bonds G s q (i,false) = radius G s i q / s := rfl

variable [DecidableEq V] [DecidableEq E]

theorem vertex_cases (I : Finset E) (x y : World N V E m) (i : Side E) :
    vertex G i (Fill.replaceWorld G I x y).1 = vertex G i x.1 ∨
      vertex G i (Fill.replaceWorld G I x y).1 = vertex G i y.1 := by
  by_cases hi : Leaf.corner G.u G.v i ∈ Fill.X G I
  · right
    simp only [vertex, Graph.A, Fill.replaceWorld, Fill.replace, piecewise_eq_of_mem _ _ _ hi]
  · left
    simp only [vertex, Graph.A, Fill.replaceWorld, Fill.replace, piecewise_eq_of_notMem _ _ _ hi]

theorem center_cases (I : Finset E) (x y : World N V E m) (i : Side E) :
    center i (Fill.replaceWorld G I x y).1 = center i x.1 ∨
      center i (Fill.replaceWorld G I x y).1 = center i y.1 := by
  by_cases hi : (i.1,true) ∈ Fill.centers I
  · right
    simp only [center, Fill.replaceWorld, Fill.replace, piecewise_eq_of_mem _ _ _ hi]
  · left
    simp only [center, Fill.replaceWorld, Fill.replace, piecewise_eq_of_notMem _ _ _ hi]

theorem drift_same (x y : World N V E m) (hi : ¬hit G I i) :
    G.drift (Fill.replaceWorld G I x y).1 (i,true) = G.drift x.1 (i,true) := by
  obtain ⟨hv, he⟩ := not_or.mp hi
  have hc : (i.1,true) ∉ Fill.centers I := fun h => he ((Fill.mem_centers (i.1,true)).mp h)
  simp only [Graph.drift, Graph.A, Fill.replaceWorld, Fill.replace,
    piecewise_eq_of_notMem _ _ _ hv, piecewise_eq_of_notMem _ _ _ hc]

theorem point_same (x y : World N V E m) (j : ℕ) (hi : ¬hit G I i) :
    point (Mesh.X (Fill.replaceWorld G I x y).2 j) (i,true) = point (Mesh.X x.2 j) (i,true) := by
  have hx (k : Fin 2) :
      Mesh.X (Fill.replaceWorld G I x y).2 j ((i,true),k) = Mesh.X x.2 j ((i,true),k) := by
    have hh : ((i,true),k) ∉ Fill.indices I := fun h => hi (.inr ((Fill.mem_indices _).mp h))
    simp only [Mesh.X_apply, Fill.replaceWorld, piecewise_eq_of_notMem _ _ _ hh]
  rw [point, point, hx, hx]

theorem bonds_same (x y : World N V E m) (j : ℕ) (s : ℝ) (hi : ¬hit G I i) (o : Bool) :
    bonds G s (now (Fill.replaceWorld G I x y) j) (i,o) = bonds G s (now x j) (i,o) := by
  simp only [bonds, Leaf.strength, now, Graph.amp, Graph.T, Graph.Z,
    point_same G x y j hi, drift_same G x y hi]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Color
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! Each level retains only sites of its chosen colour whose distance
to the compact set is close to that level. The cubes of twice the mesh
radius cover the target layers after a suitable colour choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical QFTInfra.Foundation Metric

variable {N : ℕ} {K : Set (Point 2)} {r : Spacing} {u : Fin N → ℝ}
    {s : Fin N → Fin 1000} {p q : Site}

def sites (K : Set (Point 2)) (r : Spacing) (u : Fin N → ℝ)
    (s : Fin N → Fin 1000) : Set Site :=
  {p | ∃ j, s j = color p ∧ |infDist (location r p) K - u j| ≤ 2*r.val}

def region (K : Set (Point 2)) (r : Spacing) (u : Fin N → ℝ)
    (s : Fin N → Fin 1000) : Set (Point 2) :=
  ⋃ p : ↥(sites K r u s), ball (location r p.val) (2*r.val)

theorem hit (r : Spacing) (u : Fin N → ℝ) (j : Fin N) (x : Point 2)
    (hx : |infDist x K - u j| ≤ r.val) :
    ∃ c : Fin 1000, ∀ s : Fin N → Fin 1000, s j = c → x ∈ region K r u s := by
  obtain ⟨p,hp⟩ := center r x
  have h₁ := infDist_le_infDist_add_dist (s := K) (x := x) (y := location r p)
  have h₂ := infDist_le_infDist_add_dist (s := K) (x := location r p) (y := x)
  rw [dist_comm] at h₂
  have ht : |infDist (location r p) K - u j| ≤ 2*r.val := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith only [h₁,h₂,hx,hp]
  refine ⟨color p,fun s hs => Set.mem_iUnion.mpr ⟨⟨p,j,hs,ht⟩,?_⟩⟩
  exact mem_ball.mpr (hp.trans_lt (by linarith only [show 0 < r.val from r.property]))

theorem separated (hu : ∀ i j, i ≠ j → 10*r.val ≤ |u i - u j|)
    (hp : p ∈ sites K r u s) (hq : q ∈ sites K r u s) (h : p ≠ q) :
    2*r.val + 2*r.val < dist (location r p) (location r q) := by
  obtain ⟨i,hi,hp'⟩ := hp
  obtain ⟨j,hj,hq'⟩ := hq
  have hr : 0 < r.val := r.property
  by_cases he : i = j
  · subst i
    exact lt_of_lt_of_le (by linarith only [hr]) (apart r (hi.symm.trans hj) h)
  have h₁ := infDist_le_infDist_add_dist (s := K) (x := location r p) (y := location r q)
  have h₂ := infDist_le_infDist_add_dist (s := K) (x := location r q) (y := location r p)
  rw [dist_comm] at h₂
  rw [abs_le] at hp' hq'
  have hl := hu i j he
  by_cases hd : u j ≤ u i
  · rw [abs_of_nonneg (sub_nonneg.mpr hd)] at hl
    linarith only [hr,h₁,hl,hp',hq']
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hd))] at hl
  linarith only [hr,h₂,hl,hp',hq']

theorem disjoint (hu : ∀ i j, i ≠ j → 10*r.val ≤ |u i - u j|) :
    Pairwise fun p q : ↥(sites K r u s) =>
      Disjoint (closure (ball (location r p.val) (2*r.val)))
        (closure (ball (location r q.val) (2*r.val))) := by
  intro p q hpq
  have h := separated hu p.property q.property (fun he => hpq (Subtype.ext he))
  exact (closedBall_disjoint_closedBall h).mono closure_ball_subset_closedBall
    closure_ball_subset_closedBall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
import Mathlib.Tactic.Linarith

/-! Finite patches for independent colour choices on the distance
levels of a compact separator. The same radius and the same levels
work simultaneously for all choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical QFTInfra.Foundation Metric

variable {N : ℕ} {W K : Set (Point 2)} {r : Spacing} {u : Fin N → ℝ}
    {s : Fin N → Fin 1000} {t : ℝ}

theorem contained (hn : K.Nonempty) (hu : ∀ j, u j + 4*r.val < t) :
    closure (region K r u s) ⊆ cthickening t K := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,_,hj⟩ := p.property
  have h : infDist x K < t := by
    have hh := infDist_le_infDist_add_dist (s := K) (x := x) (y := location r p.val)
    linarith only [hh,(abs_le.mp hj).2,mem_ball.mp hp,hu j]
  obtain ⟨y,hy,hd⟩ := (infDist_lt_iff hn).mp h
  exact mem_cthickening_of_dist_le _ _ _ _ hy hd.le

theorem patch (hK : IsCompact K) (hn : K.Nonempty) (ht : cthickening t K ⊆ W)
    (hu : ∀ j, u j + 4*r.val < t) (hv : ∀ i j, i ≠ j → 10*r.val ≤ |u i - u j|)
    (s : Fin N → Fin 1000) : Patch W (region K r u s) := by
  have hc := contained (s := s) hn hu
  have hr : 0 < 2*r.val := mul_pos (by norm_num) r.property
  have hf : (sites K r u s).Finite := by
    refine (Current.Lattice.Identify.location_finite (hK.cthickening (r := t)) r).subset ?_
    intro p hp
    apply hc
    exact subset_closure (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self hr⟩)
  let := hf.fintype
  exact ⟨hK.cthickening.of_isClosed_subset isClosed_closure hc,hc.trans ht,
    ↥(sites K r u s),inferInstance,fun p => ball (location r p.val) (2*r.val),
    fun p => ⟨_,_,hr,rfl⟩,disjoint hv,rfl⟩

theorem cover (hW : IsOpen W) (hK : IsCompact K) (h : K ⊆ W)
    (hn : K.Nonempty) (N : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ (r : ℝ) (u : Fin N → ℝ) (X : (Fin N → Fin 1000) → Set (Point 2)),
      0 < r ∧ (∀ j, r < u j ∧ u j < d) ∧ (∀ s, Patch W (X s)) ∧
      ∀ j x, |infDist x K - u j| ≤ r → ∃ c : Fin 1000, ∀ s, s j = c → x ∈ X s := by
  obtain ⟨t,ht,hs⟩ := hK.exists_cthickening_subset_open hW h
  obtain ⟨r,u,hu,hv⟩ := levels N (lt_min hd ht)
  have hr : 0 < r.val := r.property
  refine ⟨r.val,u,region K r u,hr,fun j => ⟨(hu j).1,?_⟩,
    patch hK hn hs (fun j => (lt_min_iff.mp (hu j).2).2) hv,hit r u⟩
  linarith only [hr,(lt_min_iff.mp (hu j).2).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

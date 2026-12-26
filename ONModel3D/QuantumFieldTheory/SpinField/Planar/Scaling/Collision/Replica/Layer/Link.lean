module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total

/-! Disjoint active supports give a separation relation stable under
splitting an edge at any active site. The extended units control its
bare edges and rescale each visible external leg by the same factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open NonGaussian
open Free (Dose Legs edge)

variable {ν : State} {r : Dose} {a b : Site → ℝ} {P N : Legs} {U : ℝ} {i j k : Site}

private theorem visible_prod (hp : ∀ i ∈ P, Outside ν r a b i.2) (U : ℝ) :
    (P.map fun i => extend ν r a b U i.2).prod =
      growth U ^ P.length * (P.map fun i => a i.2).prod := by
  have he : (P.map fun i => extend ν r a b U i.2) = P.map fun i => growth U * a i.2 :=
    List.map_congr_left fun i hi => extend_outside (hp i hi)
  rw [he, List.prod_map_mul, List.map_const', List.prod_replicate]

theorem Visible.load (he : Visible ν r a b P N) (U : ℝ) :
    Probe.load (extend ν r a b U) (extend ν r b a U) P N =
      growth U ^ (P.length + N.length) * Probe.load a b P N := by
  rw [Probe.load, Probe.load, visible_prod he.left, visible_prod he.right, pow_add]
  ac_rfl

private theorem entering (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hU : 0 ≤ U) (hi : r i = 0) (hj : r j ≠ 0) :
    edge ν i j ≤ extend ν r a b U i * extend ν r b a U j / 4 := by
  rw [extend_active hj, le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (growth_one_le hU))
    (Threshold.twoPoint_nonneg hν _)).trans (extend_edge hν ha hb hU hi hj)

variable {K : Type} [Fintype K] {f : K → Dose} {u : K → ℝ}

theorem Interior.apart_link (h : Interior ν f a b u) (m n : K) (hmn : m ≠ n)
    (x y : Site) (hx : f m x ≠ 0) (hy : f n y ≠ 0) : Link ν f a b x y := by
  refine ⟨fun l => ?_, .inl ((total_ne h.pos _ _).mpr ⟨m, Finset.mem_univ m, hx⟩)⟩
  by_cases e : m = l
  · subst l
    exact .inr (h.disjoint n m hmn.symm y hy)
  exact .inl (h.disjoint m l e x hx)

theorem Link.split (hij : Link ν f a b i j) (h : Interior ν f a b u)
    (hk : Layer.total f Finset.univ k ≠ 0) : Link ν f a b i k ∨ Link ν f a b k j := by
  obtain ⟨m, _, hm⟩ := (total_ne h.pos _ _).mp hk
  rcases hij.1 m with hi | hj
  · refine .inl ⟨fun n => ?_, .inr (.inl hk)⟩
    by_cases e : m = n
    · exact .inl (e ▸ hi)
    exact .inr (h.disjoint m n e k hm)
  · refine .inr ⟨fun n => ?_, .inl hk⟩
    by_cases e : m = n
    · exact .inr (e ▸ hj)
    exact .inl (h.disjoint m n e k hm)

theorem Interior.separated (h : Interior ν f a b u) (hν : IsFreeBoundaryState betaChi ν)
    (hU : 0 ≤ U) : Free.Separated ν (Layer.total f Finset.univ)
      (extend ν (Layer.total f Finset.univ) a b U) (extend ν (Layer.total f Finset.univ) b a U)
      (Link ν f a b) where
  split _ _ _ hij := hij.split h
  bare i j hij := by
    by_cases hi : Layer.total f Finset.univ i = 0
    · by_cases hj : Layer.total f Finset.univ j = 0
      · have hb := (hij.2.resolve_left (not_not.mpr hi)).resolve_left (not_not.mpr hj)
        exact hb.trans (div_le_div_of_nonneg_right
          (mul_le_mul (le_extend hν h.ha h.hb hU i) (le_extend hν h.hb h.ha hU j)
            (h.hb j).le (extend_pos hν h.ha h.hb hU i).le) (by norm_num))
      exact entering hν h.ha h.hb hU hi hj
    by_cases hj : Layer.total f Finset.univ j = 0
    · have hs : edge ν i j = edge ν j i := by
        rw [edge, edge, ← neg_sub j i]
        exact StatisticalMechanics.PhaseDiagram.spinTwoPoint_neg
          (Threshold.state_of_free hν).stationary _
      rw [hs, mul_comm]
      exact entering hν h.hb h.ha hU hj hi
    rw [extend_active hi, extend_active hj]
    obtain ⟨m, _, hm⟩ := (total_ne h.pos _ _).mp hi
    obtain ⟨n, _, hn⟩ := (total_ne h.pos _ _).mp hj
    exact h.apart m n (fun e => hn (e ▸ (hij.1 m).resolve_left hm)) i j hm hn

theorem Interior.allowed (h : Interior ν f a b u) (he : Visible ν (Layer.total f Finset.univ) a b P N) :
    Chain.Allowed (Layer.total f Finset.univ) (Link ν f a b) P N := by
  have hz (x : Site) (hx : Layer.total f Finset.univ x = 0) (m : K) : f m x = 0 := by
    by_contra hm
    exact (total_ne h.pos _ _).mpr ⟨m, Finset.mem_univ m, hm⟩ hx
  exact {
    plain := fun i hi j hj e =>
      ⟨fun m => .inl (hz _ (he.left i hi).1 m), .inr (.inr (he.plain i hi j hj e))⟩
    source := fun i hi _ hj => ⟨fun m => .inl (hz _ (he.left i hi).1 m), .inr (.inl hj)⟩
    target := fun j hj _ hi => ⟨fun m => .inr (hz _ (he.right j hj).1 m), .inl hi⟩ }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

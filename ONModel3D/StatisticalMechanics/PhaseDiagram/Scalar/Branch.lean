module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchTree
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BranchPath
import Mathlib.Tactic.Choose

/-! The boundary count for disjoint connected pieces in
continuity/scalar-phase §4.2. Root each component at a boundary mark.
A piece has two branches away from the root. Join one mark on each
of these branches by an abstract edge. In every subfamily the first
piece reached from the root gives a bridge of the resulting forest. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Branch

variable {V ι : Type*}

private structure Marks (G : SimpleGraph V) (B : Finset V) (D : Set V)
    (r u x y : V) : Prop where
  inside : u ∈ D
  root : r ∈ B
  toRoot : G.Reachable u r
  left : x ∈ B
  right : y ∈ B
  toLeft : G.Reachable u x
  toRight : G.Reachable u y
  sepLeft : ¬ Avoid G D r x
  sepRight : ¬ Avoid G D r y
  sep : ¬ Avoid G D x y

private theorem two_marks {G : SimpleGraph V} {B : Finset V} {D : Set V} {r u : V}
    (hu : u ∈ D) (hr : r ∈ B ∧ G.Reachable u r) (b : Fin 3 → ↥(Dᶜ))
    (hb : ∀ k, (b k).val ∈ B ∧ G.Reachable u (b k).val)
    (hs : ∀ k l, k ≠ l → ¬ (G.induce Dᶜ).Reachable (b k) (b l)) :
    ∃ x y, Marks G B D r u x y := by
  have sep {k l : Fin 3} (hne : k ≠ l) : ¬ Avoid G D (b k).val (b l).val := by
    rintro ⟨_, _, h⟩
    exact hs k l hne h
  let P (k : Fin 3) := Avoid G D r (b k).val
  have ne {k l : Fin 3} (hkl : k ≠ l) (hk : P k) : ¬ P l :=
    fun hl => sep hkl (hk.symm.trans hl)
  obtain ⟨k, l, hkl, hk, hl⟩ : ∃ k l, k ≠ l ∧ ¬ P k ∧ ¬ P l := by
    by_cases h₀ : P 0
    · exact ⟨1, 2, by decide, ne (by decide) h₀, ne (by decide) h₀⟩
    by_cases h₁ : P 1
    · exact ⟨0, 2, by decide, h₀, ne (by decide) h₁⟩
    exact ⟨0, 1, by decide, h₀, h₁⟩
  exact ⟨(b k).val, (b l).val, hu, hr.1, hr.2, (hb k).1, (hb l).1,
    (hb k).2, (hb l).2, hk, hl, sep hkl⟩

/-- Each piece separates three boundary vertices of its original component.
The graph may have other components and the ambient vertex type need not be finite. -/
theorem branch_count (G : SimpleGraph V) (B : Finset V) (J : Finset ι) (D : ι → Set V)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ i ∈ J, (G.induce (D i)).Connected)
    (hb : ∀ i ∈ J, Disjoint (D i) (B : Set V))
    (ht : ∀ i ∈ J, ∃ u ∈ D i, ∃ b : Fin 3 → ↥((D i)ᶜ),
      (∀ k, (b k).val ∈ B ∧ G.Reachable u (b k).val) ∧
      ∀ k l, k ≠ l → ¬ (G.induce (D i)ᶜ).Reachable (b k) (b l)) :
    J.card ≤ B.card := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · exact Nat.zero_le _
  obtain ⟨u₀, _, b₀, h₀, _⟩ := ht j₀ hj₀
  let : Nonempty V := ⟨u₀⟩
  let root (v : V) := Classical.epsilon fun x => x ∈ B ∧ G.Reachable v x
  have root_eq {v w : V} (h : G.Reachable v w) : root v = root w := by
    unfold root
    congr 1
    funext x
    exact propext (and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩)
  have hm : ∀ i ∈ J, ∃ u x y, Marks G B (D i) (root u) u x y := by
    intro i hi
    obtain ⟨u, hu, b, h, hs⟩ := ht i hi
    have hex : ∃ x ∈ B, G.Reachable u x := ⟨_, h 0⟩
    exact ⟨u, two_marks hu (Classical.epsilon_spec hex) b h hs⟩
  choose! u f g hm using hm
  have outside (i) (hi : i ∈ J) {x : V} (hx : x ∈ B) : x ∉ D i :=
    Set.disjoint_left.mp (hb i hi).symm hx
  refine (branch_tree_card B J f g ⟨_, (h₀ 0).1⟩
    (fun i hi => ⟨(hm i hi).left, (hm i hi).right⟩) ?_).le
  intro I hI hne
  obtain ⟨l, hl⟩ := hne
  let U := ⋃ j ∈ I, D j
  have sub (j) (hj : j ∈ I) : D j ⊆ U := fun _ h => Set.mem_iUnion₂_of_mem hj h
  have ml := hm l (hI hl)
  have hr : root (u l) ∉ U := by
    intro h
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp h
    exact outside j (hI hj) ml.root hx
  obtain ⟨w, hw, hw'⟩ := first_hit ml.toRoot.symm hr
    (fun h => h.notMem_right (sub l hl ml.inside))
  obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp hw
  have mi := hm i (hI hi)
  have hfi := outside i (hI hi) mi.left
  refine ⟨i, hi, {x | Avoid G (D i) (f i) x}, ⟨hfi, hfi, .rfl⟩, mi.sep, ?_⟩
  intro j hj hji
  have mj := hm j (hI hj)
  have hdis := hd i (hI hi) j (hI hj) hji.symm
  have hrw := hw' (D j) (sub j hj) (Set.disjoint_left.mp hdis hwi)
  have hf := outside i (hI hi) mj.left
  have hfg : Avoid G (D i) (f j) (g j) := by
    by_contra hn
    obtain ⟨v, hv, hv'⟩ := first_hit (mj.toLeft.symm.trans mj.toRight) hf hn
    have hwv := inside (hc i (hI hi)) hdis hwi hv
    have hfv := hv' ∅ (Set.empty_subset _) (Set.notMem_empty _)
    have he : root (u l) = root (u j) := root_eq <|
      (((ml.toRoot.trans hrw.reachable).trans hwv.reachable).trans
        hfv.reachable.symm).trans mj.toLeft.symm
    rw [he] at hrw
    exact hn (same_branch hdis (hc i (hI hi)) (hc j (hI hj)) hwi hrw
      hf (outside i (hI hi) mj.right) (outside j (hI hj) mj.left) (outside j (hI hj) mj.right)
      (mj.toRoot.symm.trans mj.toLeft) (mj.toRoot.symm.trans mj.toRight)
      mj.sepLeft mj.sepRight)
  exact ⟨fun h => Avoid.trans h hfg, fun h => Avoid.trans h hfg.symm⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

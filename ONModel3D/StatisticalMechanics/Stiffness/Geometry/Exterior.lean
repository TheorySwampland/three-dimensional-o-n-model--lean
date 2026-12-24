module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Fill
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A filled set lies in every box around the original set, its complement is
joined, and an obstacle whose filled component contains a given site has a path
whose extent is comparable to its distance, continuity/road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {A K D : Set Site} {x y z c d p q : Site} {i j : Fin 3} {l : ℕ}

/-- A straight half line in a set stays in one component. -/
theorem ray_cluster (hd : d = Pi.single i 1 ∨ d = -Pi.single i 1)
    (h : ∀ t : ℕ, z + (t:ℤ) • d ∈ A) (t : ℕ) : z + (t:ℤ) • d ∈ cluster A z := by
  induction t with
  | zero => simpa using mem_cluster_self A z
  | succ t ih =>
    have he : z + ((t+1:ℕ):ℤ) • d = z + (t:ℤ) • d + d := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    refine SimpleGraph.Reachable.trans ih (linked_adj.mpr ⟨h t, h (t+1), i, ?_⟩).reachable
    rw [he]
    rcases hd with rfl | rfl
    · exact .inl rfl
    · exact .inr (by abel)

theorem ray_infinite (hd : d = Pi.single i 1 ∨ d = -Pi.single i 1)
    (h : ∀ t : ℕ, z + (t:ℤ) • d ∈ A) : (cluster A z).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => z + (t:ℤ) • d) ?_
    (ray_cluster hd h)
  intro s t hst
  have := congrFun hst i
  rcases hd with rfl | rfl <;> simpa using this

theorem fill_le {a : ℤ} (h : ∀ z ∈ K, z i ≤ a) (hz : z ∈ fill K) : z i ≤ a := by
  by_contra hn
  refine ray_infinite (i := i) (.inl rfl) (fun t hk => hn ?_) hz
  have := h _ hk
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
  omega

theorem fill_ge {a : ℤ} (h : ∀ z ∈ K, a ≤ z i) (hz : z ∈ fill K) : a ≤ z i := by
  by_contra hn
  refine ray_infinite (i := i) (.inr rfl) (fun t hk => hn ?_) hz
  have := h _ hk
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_eq_same, smul_eq_mul] at this
  omega

theorem fill_box (h : K ⊆ (move c (box l) : Set Site)) : fill K ⊆ (move c (box l) : Set Site) := by
  refine fun z hz => mem_move_box.mpr fun i => abs_le.mpr ⟨?_, ?_⟩
  · have := fill_ge (i := i) (a := c i - l) (fun z hz => by
      have := abs_le.mp (mem_move_box.mp (h hz) i)
      omega) hz
    omega
  · have := fill_le (i := i) (a := c i + l) (fun z hz => by
      have := abs_le.mp (mem_move_box.mp (h hz) i)
      omega) hz
    omega

theorem finite_box (h : K.Finite) (c : Site) : ∃ l : ℕ, K ⊆ (move c (box l) : Set Site) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall c).mp h.isBounded
  refine ⟨⌈r⌉₊, fun z hz => mem_move_box.mpr (dist_le_iff.mp ?_)⟩
  exact (Metric.mem_closedBall.mp (hr hz)).trans (Nat.le_ceil r)

theorem fill_finite (h : K.Finite) : (fill K).Finite := by
  obtain ⟨l, hl⟩ := finite_box h 0
  exact (Finset.finite_toSet _).subset (fill_box hl)

private theorem line_reachable (h : ∀ k, Function.update x j k ∈ A) (m : ℤ) :
    (linked A).Reachable x (Function.update x j m) := by
  have hs (k : ℤ) : (linked A).Adj (Function.update x j k) (Function.update x j (k+1)) := by
    refine linked_adj.mpr ⟨h k, h (k+1), j, .inl ?_⟩
    ext m
    by_cases hm : m = j
    · subst m; simp
    · simp [hm]
  have ha (k : ℤ) : (linked A).Reachable (Function.update x j 0) (Function.update x j k) := by
    induction k using Int.induction_on with
    | zero => exact .rfl
    | succ k ih => exact ih.trans (hs k).reachable
    | pred k ih =>
      have := hs (-(k:ℤ)-1)
      rw [sub_add_cancel] at this
      exact ih.trans this.symm.reachable
  have h₀ := ha (x j)
  rw [Function.update_eq_self] at h₀
  exact h₀.symm.trans (ha m)

private theorem others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ m, m = i ∨ m = j ∨ m = k := by decide

/-- The complement of a box is joined. -/
theorem outside_joined (c : Site) (l : ℕ) : Joined ((move c (box l) : Set Site)ᶜ) := by
  have hm {z : Site} : z ∈ ((move c (box l) : Set Site)ᶜ) ↔ ∃ i, (l:ℤ) < |z i - c i| := by
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_move_box]
    push Not
    rfl
  let p : Site := fun i => c i + l + 1
  have key (x : Site) (hx : x ∈ ((move c (box l) : Set Site)ᶜ)) :
      (linked ((move c (box l) : Set Site)ᶜ)).Reachable x p := by
    obtain ⟨i, hi⟩ := hm.mp hx
    obtain ⟨j, k, hij, hik, hjk, hall⟩ := others i
    have hp (m : Fin 3) : (l:ℤ) < |p m - c m| := by
      rw [show p m - c m = l+1 by simp only [p]; ring, abs_of_pos (by omega)]
      omega
    have h₁ := line_reachable (A := ((move c (box l) : Set Site)ᶜ)) (x := x) (j := j)
      (fun t => hm.mpr ⟨i, by rwa [Function.update_of_ne hij]⟩) (p j)
    have h₂ := line_reachable (A := ((move c (box l) : Set Site)ᶜ))
      (x := Function.update x j (p j)) (j := k)
      (fun t => hm.mpr ⟨i, by rwa [Function.update_of_ne hik, Function.update_of_ne hij]⟩) (p k)
    have h₃ := line_reachable (A := ((move c (box l) : Set Site)ᶜ))
      (x := Function.update (Function.update x j (p j)) k (p k)) (j := i)
      (fun t => hm.mpr ⟨j, by
        rw [Function.update_of_ne hij.symm, Function.update_of_ne hjk, Function.update_self]
        exact hp j⟩) (p i)
    have he : Function.update (Function.update (Function.update x j (p j)) k (p k)) i (p i) = p := by
      ext m
      rcases hall m with rfl | rfl | rfl
      · simp
      · simp [hij.symm, hjk]
      · simp [hik.symm]
    rw [he] at h₃
    exact h₁.trans (h₂.trans h₃)
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The complement of a filled finite set is joined. -/
theorem fill_compl_joined (hK : K.Finite) : Joined (fill K)ᶜ := by
  obtain ⟨l, hl⟩ := finite_box hK 0
  have hs : ((move 0 (box l) : Set Site)ᶜ) ⊆ Kᶜ := Set.compl_subset_compl.mpr hl
  have hx {x : Site} (hx : x ∈ (fill K)ᶜ) :
      ∃ u ∈ ((move 0 (box l) : Set Site)ᶜ), u ∈ cluster Kᶜ x := by
    by_contra hn
    push Not at hn
    exact hx ((Finset.finite_toSet (move 0 (box l))).subset fun y hy =>
      by_contra fun h => hn y h hy)
  intro x hx' y hy'
  obtain ⟨u, hu, hxu⟩ := hx hx'
  obtain ⟨v, hv, hyv⟩ := hx hy'
  have h : y ∈ cluster Kᶜ x := SimpleGraph.Reachable.trans hxu
    (((outside_joined 0 l u hu v hv).mono (linked_mono hs)).trans hyv.symm)
  refine (cluster_joined Kᶜ x x (mem_cluster_self _ _) y h).mono (linked_mono fun z hz hk => hx' ?_)
  have : (cluster Kᶜ z).Finite := hk
  rwa [cluster_eq hz] at this

/-- The original set has the same extent as the filled set. -/
theorem fill_extent {n : ℕ} (hp : p ∈ fill K) (hq : q ∈ fill K) (h : (n:ℝ) ≤ dist p q)
    (hn : 0 < n) : ∃ a ∈ K, ∃ b ∈ K, (n:ℝ) ≤ dist a b := by
  have hd : ∃ i, (n:ℤ) ≤ |p i - q i| := by
    by_contra hc
    push Not at hc
    have : dist p q ≤ ((n-1:ℕ):ℝ) := dist_le_iff.mpr fun i => by
      have := hc i
      omega
    rw [Nat.cast_sub hn] at this
    norm_num at this
    linarith
  obtain ⟨i, hi⟩ := hd
  have key {p q : Site} (hp : p ∈ fill K) (hq : q ∈ fill K) (hi : (n:ℤ) ≤ p i - q i) :
      ∃ a ∈ K, ∃ b ∈ K, (n:ℝ) ≤ dist a b := by
    obtain ⟨a, ha, hpa⟩ : ∃ a ∈ K, p i ≤ a i := by
      by_contra hc
      push Not at hc
      have := fill_le (i := i) (a := p i - 1) (fun z hz => by have := hc z hz; omega) hp
      omega
    obtain ⟨b, hb, hqb⟩ : ∃ b ∈ K, b i ≤ q i := by
      by_contra hc
      push Not at hc
      have := fill_ge (i := i) (a := q i + 1) (fun z hz => by have := hc z hz; omega) hq
      omega
    refine ⟨a, ha, b, hb, le_trans ?_ (dist_le_pi_dist a b i)⟩
    rw [Int.dist_eq]
    have : (n:ℤ) ≤ |a i - b i| := le_trans (by omega) (le_abs_self _)
    exact_mod_cast this
  rcases le_abs.mp hi with hi | hi
  · exact key hp hq hi
  · exact key hq hp (by omega)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end

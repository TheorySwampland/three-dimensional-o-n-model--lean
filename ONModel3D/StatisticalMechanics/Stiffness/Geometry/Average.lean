module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-step inequality is transported along a simple path and averaged over a
finite family of paths with a common start. The result only involves the
probability that a site is used and the law of the last site,
continuity/stem.md section 3 and continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {ι : Type*} {u v : Site} {n : ℕ} {h T : Site → ℝ} {c A B : ℝ} {p e : Site → ℝ}

private theorem walk_chain {G : SimpleGraph Site} {x y : Site} (w : G.Walk x y)
    (hs : ∀ a ∈ w.support, ∀ b ∈ w.support.tail, G.Adj a b → h a ≤ T a + h b + c)
    (hT : ∀ z ∈ w.support, 0 ≤ T z) :
    h x ≤ (w.support.map T).sum + c * w.length + h y := by
  induction w with
  | nil => simpa using hT _ (by simp)
  | @cons x a y hxa w ih =>
    have h₁ := hs x (by simp) a (by simp) hxa
    have h₂ := ih (fun p hp q hq => hs p (by simp [hp]) q (by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail hq)) fun z hz => hT z (by simp [hz])
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons, SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- Transport from the start to the end of a connected finite set. Steps back
into the start are not needed. -/
theorem chain {P : Finset Site} (hP : Joined (P : Set Site)) (hu : u ∈ P) (hv : v ∈ P)
    (hc : 0 ≤ c) (hT : ∀ z ∈ P, 0 ≤ T z)
    (hs : ∀ x ∈ P, ∀ y ∈ P, y ≠ u → (linked Set.univ).Adj x y → h x ≤ T x + h y + c) :
    h u ≤ ∑ z ∈ P, T z + h v + c * P.card := by
  obtain ⟨w, hw, hl, hm⟩ := short_path (hP u hu v hv) hu
  have hnd := hw.support_nodup
  have h₁ := walk_chain w (h := h) (T := T) (c := c) (fun a ha b hb hab => by
    refine hs a (hm a ha) b (hm b (List.mem_of_mem_tail hb)) ?_ (linked_mono (Set.subset_univ _) hab)
    intro he
    rw [← SimpleGraph.Walk.cons_tail_support] at hnd
    exact (List.nodup_cons.mp hnd).1 (he ▸ hb)) fun z hz => hT z (hm z hz)
  have h₂ : (w.support.map T).sum ≤ ∑ z ∈ P, T z := by
    rw [← List.sum_toFinset T hnd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hm z (List.mem_toFinset.mp hz))
      fun z hz _ => hT z hz
  have h₃ : c * w.length ≤ c * P.card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) hc
  linarith

/-- The probabilities of use and the law of the last site for a spread family
of paths of length of order `n`. -/
structure RayLaw (n : ℕ) (u : Site) (p e : Site → ℝ) (A B : ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  tip_nonneg : ∀ z, 0 ≤ e z
  decay : ∀ z, p z ≤ A / (1 + dist z u)^2
  tip_le : ∀ z, e z ≤ B / (n:ℝ)^3
  near : ∀ z ∉ move u (box (2*n)), p z = 0
  tip_near : ∀ z ∉ move u (box (2*n)), e z = 0
  tip_sum : ∑ z ∈ move u (box (2*n)), e z = 1
  length : ∑ z ∈ move u (box (2*n)), p z ≤ 6*n+1
  transport : ∀ (h T : Site → ℝ) (c : ℝ), 0 ≤ c → (∀ z ∈ move u (box (2*n)), 0 ≤ T z) →
    (∀ x ∈ move u (box (2*n)), ∀ y ∈ move u (box (2*n)), y ≠ u →
      (linked Set.univ).Adj x y → h x ≤ T x + h y + c) →
    h u ≤ ∑ z ∈ move u (box (2*n)), p z * T z + ∑ z ∈ move u (box (2*n)), e z * h z + c * (6*n+1)

/-- The fraction of a finite family with a given property. -/
def fraction (Ω : Finset ι) (q : ι → Prop) : ℝ := ((Ω.filter q).card : ℝ) / Ω.card

theorem fraction_nonneg (Ω : Finset ι) (q : ι → Prop) : 0 ≤ fraction Ω q := by
  unfold fraction
  positivity

theorem fraction_le {Ω : Finset ι} (hΩ : Ω.Nonempty) {q : ι → Prop} [DecidablePred q] {X : ℝ}
    (hX : 0 < X) (h : ((Ω.filter q).card : ℝ) * X ≤ A * Ω.card) : fraction Ω q ≤ A / X := by
  have hN : (0:ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  rw [fraction, div_le_div_iff₀ hN hX]
  convert h

theorem fraction_le_one (Ω : Finset ι) (q : ι → Prop) : fraction Ω q ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)

private theorem sum_fraction (Ω : Finset ι) (S : Finset Site) (q : ι → Site → Prop) (F : Site → ℝ) :
    ∑ z ∈ S, fraction Ω (fun ω => q ω z) * F z =
      (∑ ω ∈ Ω, ∑ z ∈ S, if q ω z then F z else 0) / Ω.card := by
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fraction]
  ring

theorem rayLaw_of_paths {Ω : Finset ι} (hΩ : Ω.Nonempty) {P : ι → Finset Site} {v : ι → Site}
    (hJ : ∀ ω ∈ Ω, Joined (P ω : Set Site)) (hu : ∀ ω ∈ Ω, u ∈ P ω)
    (hv : ∀ ω ∈ Ω, v ω ∈ P ω) (hP : ∀ ω ∈ Ω, P ω ⊆ move u (box (2*n)))
    (hL : ∀ ω ∈ Ω, (P ω).card ≤ 6*n+1)
    (hA : ∀ z, fraction Ω (fun ω => z ∈ P ω) ≤ A / (1 + dist z u)^2)
    (hB : ∀ z, fraction Ω (fun ω => v ω = z) ≤ B / (n:ℝ)^3) :
    RayLaw n u (fun z => fraction Ω fun ω => z ∈ P ω) (fun z => fraction Ω fun ω => v ω = z) A B := by
  have hN : (0:ℝ) < Ω.card := by exact_mod_cast hΩ.card_pos
  let S := move u (box (2*n))
  have use (F : Site → ℝ) : ∑ z ∈ S, fraction Ω (fun ω => z ∈ P ω) * F z =
      (∑ ω ∈ Ω, ∑ z ∈ P ω, F z) / Ω.card := by
    rw [sum_fraction Ω S (fun ω z => z ∈ P ω)]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    exact (Finset.sum_subset (hP ω hω) fun z _ hz => ite_eq_right hz).symm.trans
      (Finset.sum_congr rfl fun z hz => ite_eq_left hz)
  have ends (F : Site → ℝ) : ∑ z ∈ S, fraction Ω (fun ω => v ω = z) * F z =
      (∑ ω ∈ Ω, F (v ω)) / Ω.card := by
    rw [sum_fraction Ω S (fun ω z => v ω = z)]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    exact (Finset.sum_eq_single_of_mem (v ω) (hP ω hω (hv ω hω))
      fun z _ hz => ite_eq_right hz.symm).trans (ite_eq_left rfl)
  have zero {q : ι → Prop} (h : ∀ ω ∈ Ω, ¬ q ω) : fraction Ω q = 0 := by
    rw [fraction, Finset.filter_eq_empty_iff.mpr fun ω hω => h ω hω]
    simp
  refine ⟨fun z => fraction_nonneg _ _, fun z => fraction_nonneg _ _, hA, hB,
    fun z hz => zero fun ω hω h => hz (hP ω hω h),
    fun z hz => zero fun ω hω h => hz (h ▸ hP ω hω (hv ω hω)), ?_, ?_, ?_⟩
  · have := ends fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, div_self hN.ne'] at this
    exact this
  · have := use fun _ => 1
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    change ∑ z ∈ S, _ ≤ _
    rw [this, div_le_iff₀ hN]
    calc _ ≤ ∑ _ω ∈ Ω, (6*n+1:ℝ) := Finset.sum_le_sum fun ω hω => by exact_mod_cast hL ω hω
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro h T c hc hT hs
    change _ ≤ ∑ z ∈ S, _ + ∑ z ∈ S, _ + _
    rw [use, ends, ← add_div, div_add' _ _ _ hN.ne', le_div_iff₀ hN]
    calc h u * Ω.card = ∑ _ω ∈ Ω, h u := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ ω ∈ Ω, (∑ z ∈ P ω, T z + h (v ω) + c * (6*n+1)) := Finset.sum_le_sum fun ω hω => by
          have h₁ := chain (hJ ω hω) (hu ω hω) (hv ω hω) hc (fun z hz => hT z (hP ω hω hz))
            fun x hx y hy => hs x (hP ω hω hx) y (hP ω hω hy)
          have h₂ : c * (P ω).card ≤ c * (6*n+1) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hL ω hω) hc
          linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end

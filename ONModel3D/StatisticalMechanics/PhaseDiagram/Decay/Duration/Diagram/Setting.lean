module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Append

/-! Setting up the auxiliary field near a point outside the table. The original directions
are chosen on a short arc, and all the auxiliary ones are opposite to that arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

variable {g : Fin N → ℝ} {B L K Z : ℝ} {d : ℕ}

theorem setting_of_field (hs : 1 ≤ s.card) (hd : A.card = d) (hdj : Disjoint s A)
    (hf : ∀ k, ∑ t ∈ univ.erase i, f k t ^ 2 = 1) (hp : Apart p)
    (hw : ∀ k ∈ s, ∀ l ∈ s, edge i f p k l ≤ 1)
    (ha : ∀ k ∈ A, ∀ l ∈ A, skew i (f k) (f l) = 0) (hz : 0 < Z) (hk : 1 ≤ K)
    (hfield : ∀ z : ℝ, Z ≤ z → z ≤ 2 * Z → ∃ H : Fin n → ℝ,
      ∀ k ∈ s, (2 * scale s.card ≤ H k ∧ H k ≤ K * scale s.card) ∧
        ∀ l ∈ A, |z * edge i f p k l - H k| ≤ 1 / d) : Setting i f p s A d K Z := by
  refine ⟨hs, hd, hdj, hf, hp, hw, ha, hz, fun z h1 h2 => ?_⟩
  obtain ⟨H, hH⟩ := hfield z h1 h2
  have hu (v) (hv : v ∈ seats A ∅) := base_mem (seats_subset (empty_subset _) hv)
  refine ⟨fun v => H (ofLex v).1, ⟨fun _ _ => edge_comm _ _, fun a ha b hb =>
    ⟨edge_nonneg (fun l => (hf l).le) _ _, hw _ (base_mem ha) _ (base_mem hb)⟩,
    fun v hv => (hH _ (base_mem hv)).1, ?_, ?_, hk⟩,
    ⟨seats_disjoint hdj, fun a h₁ b h₂ => ?_,
      fun _ h₁ _ h₂ => (hH _ (base_mem h₁)).2 _ (hu _ h₂), ?_⟩⟩
  · rw [card_seats, scale, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · exact one_pos.trans_le (scale_one hs)
  · rw [weights, edge, ha _ (hu _ h₁) _ (hu _ h₂), zero_mul]
  · rw [card_seats, card_empty, Nat.add_zero, hd]

theorem field_bounds {q o : Space} {u : Fin N → ℝ} {r D : ℝ} (hr : 0 < r)
    (hd : 1 ≤ ‖o - q‖) (hd' : ‖o - q‖ ≤ D) (hK : 8 * D ≤ K)
    (hs : 1 ≤ skew i g u) (hs' : skew i u g ≤ 2)
    {z : ℝ} (hz : 2 * D * r ≤ z) (hz' : z ≤ 2 * (2 * D * r)) :
    2 * r ≤ z * farEdge i u g q o ∧ z * farEdge i u g q o ≤ K * r := by
  rw [skew_comm] at hs
  have hd0 := one_pos.trans_le hd
  have hD := hd0.trans_le hd'
  have hz0 := (by positivity : 0 < 2 * D * r).trans_le hz
  rw [farEdge, norm_sub_rev, ← mul_assoc, ← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hd0]
    exact (show 2 * r * ‖o - q‖ ≤ 2 * D * r by nlinarith).trans
      (hz.trans (le_mul_of_one_le_right hz0.le hs))
  · refine (div_le_self (mul_nonneg hz0.le (zero_le_one.trans hs)) hd).trans ?_
    refine (mul_le_mul hz' hs' (zero_le_one.trans hs) (by positivity)).trans ?_
    nlinarith

theorem extend_setting (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hp : Apart p) (hbox : ∀ k l, ‖p k - p l‖ ≤ L)
    (hf : ∀ k, ∑ t ∈ univ.erase i, f k t ^ 2 = 1)
    (hg : ∑ t ∈ univ.erase i, g t ^ 2 = 1)
    (hgf : ∀ k, 1 ≤ skew i g (f k))
    (hw : ∀ k l, edge i f p k l ≤ 1)
    (hd : 1 ≤ d) (hk : 8 * (6 * L + 6) ≤ K) :
    ∃ (m : ℕ) (e : Fin n ↪ Fin m) (F : Fin m → Fin N → ℝ)
      (q : Fin m → Space) (T : Finset (Fin m)) (Z : ℝ),
      (∀ k, F (e k) = f k) ∧ (∀ k, q (e k) = p k) ∧
        Setting i F q (univ.map e) T d K Z := by
  obtain ⟨o, _, ho⟩ := exists_point p hL hbox hp
  let Z := 2 * (6 * L + 6) * scale n
  have hr : 0 < scale n := one_pos.trans_le (scale_one hn)
  have hZ : 0 < Z := by unfold Z; positivity
  have hnear := near_edges i f g (o := o) (fun k => (ho k).1) hZ hd
  obtain ⟨m, e, q, T, hq, he, hdj, hc, ht⟩ := add_points hp hnear d
  let F := Function.extend e f (fun _ => g)
  have h1 (k) : F (e k) = f k := e.injective.extend_apply _ _ _
  have h2 (k) (hk' : k ∈ T) : F k = g :=
    Function.extend_apply' _ _ k (fun h => by
      obtain ⟨l, rfl⟩ := h
      exact disjoint_left.mp hdj (mem_map_of_mem e (mem_univ l)) hk')
  have h3 : (univ.map e).card = n := by rw [card_map, card_univ, Fintype.card_fin]
  refine ⟨m, e, F, q, T, Z, h1, he, setting_of_field (by rwa [h3]) hc hdj ?_ hq
    (fun k h₁ l h₂ => ?_) (fun k h₁ l h₂ => ?_) hZ (by linarith) ?_⟩
  · intro k
    by_cases h : ∃ a, e a = k
    · obtain ⟨a, rfl⟩ := h
      rw [h1]
      exact hf _
    · rw [show F k = g from Function.extend_apply' _ _ _ h]
      exact hg
  · obtain ⟨a, _, rfl⟩ := mem_map.mp h₁
    obtain ⟨b, _, rfl⟩ := mem_map.mp h₂
    rw [edge, h1, h1, he, he]
    exact hw _ _
  · rw [h2 _ h₁, h2 _ h₂]
    have hzero : skew i g g = 0 := by
      rw [skew, sub_eq_zero, ← hg]
      exact sum_congr rfl fun _ _ => sq _
    exact hzero
  intro z hz hz'
  refine ⟨fun k => z * farEdge i (F k) g (q k) o, fun k h₁ => ?_⟩
  obtain ⟨a, _, rfl⟩ := mem_map.mp h₁
  simp only [h3, h1, he]
  refine ⟨field_bounds hr (ho a).1 (ho a).2 hk (hgf a)
    (skew_bounds (hf a).le hg.le).2 hz hz', fun l hl => ?_⟩
  rw [edge, h1, h2 l hl, he]
  exact ht l hl a z hz hz'

/-- Exponential times `n ^ n`, with a common base for all orders and configurations in
the given box, when the directions compensate the Newton singularities. -/
theorem uniform (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hL : Low i j ν)
    (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν) (hbox : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : Fin n → Space,
      Apart p → (∀ k l, ‖p k - p l‖ ≤ L) →
      ∀ (f : Fin n → Fin N → ℝ) (g : Fin N → ℝ),
        (∀ k, ∑ t ∈ univ.erase i, f k t ^ 2 = 1) →
        (∑ t ∈ univ.erase i, g t ^ 2 = 1) → (∀ k, 1 ≤ skew i g (f k)) →
        (∀ k l, edge i f p k l ≤ 1) →
        ∀ᶠ R in atTop, word i j ν R f (fun k => corner R (p k)) univ univ ≤
          C ^ n * (n : ℝ) ^ n := by
  obtain ⟨B, hb⟩ := hα.norm_le
  let K := max (8 * (6 * L + 6)) (4 * (B ^ 2 + 1))
  have h1 : 8 * (6 * L + 6) ≤ K := le_max_left _ _
  have h2 : B ^ 2 + 1 ≤ K / 4 := by linarith [show 4 * (B ^ 2 + 1) ≤ K from le_max_right _ _]
  refine ⟨growth K, growth_pos (by linarith), fun n hn p hp hD f g hf hg hgf hw => ?_⟩
  obtain ⟨d, hd⟩ := (eventually_enough n K).exists
  obtain ⟨m, e, F, q, T, Z, he, he', ht⟩ := extend_setting hn hbox hp hD hf hg hgf hw hd.1 h1
  have h3 : (univ.map e).card = n := by simp
  have h4 := high h hij hL hP hα hb h2 ht (by rwa [h3])
  simpa only [word_map e F q he he', h3] using h4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end

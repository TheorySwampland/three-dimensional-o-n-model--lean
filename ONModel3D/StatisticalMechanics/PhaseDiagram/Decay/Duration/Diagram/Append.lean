module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.High
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Density

/-! Adding arbitrarily many distinct magnetic points close to an auxiliary position.
All coordinate projections remain separated in the extended configuration. -/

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

variable {o : Space} {P : Space → Prop}

theorem near_apart (hp : Apart p) (hP : ∀ᶠ q in 𝓝 o, P q) :
    ∃ q, P q ∧ Apart (Fin.snoc p q : Fin (n + 1) → Space) := by
  let f (t : ℝ) : Space := WithLp.toLp 2 fun a => o a + t
  have ht : Tendsto f (𝓝 0) (𝓝 o) := by
    have h1 : Continuous f := by unfold f; fun_prop
    have he : Tendsto f (𝓝 0) (𝓝 (f 0)) := h1.continuousAt
    simpa only [show f 0 = o by ext a; exact add_zero _] using he
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hP)
  have hi := Set.Ioo_infinite (show 0 < δ from hδ)
  obtain ⟨t, ht', hn⟩ := hi.exists_notMem_finite
    (Set.finite_range fun z : Fin n × Fin 3 => p z.1 z.2 - o z.2)
  have hne (l : Fin n) (a : Fin 3) : f t a ≠ p l a := by
    intro he
    change o a + t = p l a at he
    exact hn ⟨(l, a), by simp only [← he]; ring⟩
  refine ⟨f t, h (by rw [dist_zero_right, Real.norm_of_nonneg ht'.1.le]; exact ht'.2),
    fun k l hkl a => ?_⟩
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last => exact absurd rfl hkl
    | cast l => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hne _ _
  | cast k =>
    induction l using Fin.lastCases with
    | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (hne _ _).symm
    | cast l =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp k l (fun he => hkl (by rw [he])) a

theorem add_points (hp : Apart p) (hP : ∀ᶠ q in 𝓝 o, P q) (d : ℕ) :
    ∃ (m : ℕ) (e : Fin n ↪ Fin m) (q : Fin m → Space) (T : Finset (Fin m)),
      Apart q ∧ (∀ k, q (e k) = p k) ∧ Disjoint (univ.map e) T ∧ T.card = d ∧
        ∀ a ∈ T, P (q a) := by
  induction d with
  | zero =>
    exact ⟨n, Function.Embedding.refl _, p, ∅, hp, fun _ => rfl, disjoint_empty_right _,
      card_empty, by simp⟩
  | succ d ih =>
    obtain ⟨m, e, q, T, hq, he, hd, hc, ht⟩ := ih
    obtain ⟨a, ha, hqa⟩ := near_apart hq hP
    have hlast : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    refine ⟨m + 1, e.trans Fin.castSuccEmb, Fin.snoc q a, insert (Fin.last m)
      (T.map Fin.castSuccEmb), hqa, fun k => ?_, disjoint_left.mpr ?_, ?_, fun k hk => ?_⟩
    · simp [he]
    · intro b hb hb'
      obtain ⟨k, _, rfl⟩ := mem_map.mp hb
      rcases mem_insert.mp hb' with h1 | h1
      · exact Fin.castSucc_ne_last (e k) h1
      · obtain ⟨b, hb, he'⟩ := Finset.mem_map.mp h1
        have hbe : b = e k := (Fin.castSucc_injective m) he'
        exact disjoint_left.mp hd (mem_map_of_mem _ (mem_univ k)) (hbe ▸ hb)
    · rw [card_insert_of_notMem hlast, card_map, hc]
    · rcases mem_insert.mp hk with hk | hk
      · rw [hk, Fin.snoc_last]
        exact ha
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp hk
        simpa using ht b hb

theorem word_map {m : ℕ} (e : Fin n ↪ Fin m)
    (F : Fin m → Fin N → ℝ) (q : Fin m → Space)
    (hF : ∀ k, F (e k) = f k) (hq : ∀ k, q (e k) = p k)
    (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) :
    word i j ν R F (fun l => corner R (q l)) (univ.map e) (univ.map e) =
      word i j ν R f (fun l => corner R (p l)) univ univ := by
  simp only [word, Selector.Circle.read, prod_map, hF, hq, Finset.sdiff_self, card_empty, card_map]

/-- The edge from a mark to an auxiliary vertex. -/
def farEdge (i : Fin N) (u g : Fin N → ℝ) (p q : Space) : ℝ := skew i u g * ‖p - q‖⁻¹

theorem near_edges (i : Fin N) (f : Fin n → Fin N → ℝ) (g : Fin N → ℝ)
    (ho : ∀ k, 1 ≤ ‖o - p k‖) {Z : ℝ} (hZ : 0 < Z) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ q in 𝓝 o, ∀ k, ∀ z : ℝ, Z ≤ z → z ≤ 2 * Z →
      |z * farEdge i (f k) g (p k) q - z * farEdge i (f k) g (p k) o| ≤ 1 / d := by
  refine Filter.eventually_all.mpr fun k => ?_
  have hn : ‖p k - o‖ ≠ 0 := by rw [norm_sub_rev]; exact (one_pos.trans_le (ho k)).ne'
  have hc : ContinuousAt (farEdge i (f k) g (p k)) o :=
    continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).norm.inv₀ hn)
  have ht := Metric.tendsto_nhds.mp hc.tendsto (1 / d / (2 * Z)) (by positivity)
  filter_upwards [ht] with q hq z hz hz'
  rw [Real.dist_eq] at hq
  rw [← mul_sub, abs_mul, abs_of_pos (hZ.trans_le hz)]
  exact (mul_le_mul_of_nonneg_right hz' (abs_nonneg _)).trans
    ((lt_div_iff₀' (by positivity : 0 < 2 * Z)).mp hq).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end

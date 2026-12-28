module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Event

/-! The length of a short screening interval does not determine
the amplitude of its single wave. Record only the actual sampled
levels and the order of the intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Budget Height Height.Wave

structure Run (k N : ℕ) (L : List Segment) : Prop where
  bounded : ∀ s ∈ L, s.v ≤ N
  fit : ∀ s ∈ L, s.u + layers k s ≤ s.v
  ordered : L.Pairwise fun s t => t.v ≤ s.u

namespace Run

variable {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J N M n : ℕ} {s : Segment}
    {L P T : List Segment} {F : Space → ℝ} {ω ω' : ℕ → Coeff}

theorem of_admissible (h : Admissible X η k₀ k J N L)
    (hk₀ : 0 < k₀) (_hk : 0 < k) : Run k N L :=
  ⟨h.bounded,fun s hs => valid_layers_le (h.valid s hs) hk₀,
    h.ordered.imp fun ht => ht.1⟩

theorem sublist (h : Run k N L) (hp : P.Sublist L) : Run k N P :=
  ⟨fun s hs => h.bounded s (hp.subset hs),fun s hs => h.fit s (hp.subset hs),
    h.ordered.sublist hp⟩

theorem tail (h : Run k N (s::L)) : Run k s.u L :=
  ⟨(List.pairwise_cons.mp h.ordered).1,fun t ht => h.fit t (.tail _ ht),
    (List.pairwise_cons.mp h.ordered).2⟩

theorem lt (h : Run k N L) (hk : 0 < k) {t : Segment} (ht : t ∈ L) :
    t.u < t.v := by
  have hf := h.fit t ht
  unfold layers at hf
  split at hf <;> omega

theorem past_eq (h : Run k N (L ++ s::T)) (hk : 0 < k) :
    Experiment.past (L ++ s::T) s = L := by
  obtain ⟨_,hq,ht⟩ := List.pairwise_append.mp h.ordered
  have hp : L.filter (fun t => decide (s.v < t.v)) = L := by
    refine List.filter_eq_self.mpr fun t ht' => decide_eq_true ?_
    exact lt_of_le_of_lt (ht t ht' s List.mem_cons_self) (h.lt hk (List.mem_append_left _ ht'))
  have hn : (s::T).filter (fun t => decide (s.v < t.v)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun t ht' => ?_
    rw [decide_eq_true_eq,not_lt]
    rcases List.mem_cons.mp ht' with rfl|hm
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hq).1 t hm).trans (h.lt hk (by simp : s ∈ L ++ s::T)).le
  rw [Experiment.past,List.filter_append,hp,hn,List.append_nil]

theorem compose_eq (hL : Run k N L)
    (he : ∀ s ∈ L, ∀ j, s.u < j → j ≤ s.v → ω j = ω' j) (δ : ℝ) (M : ℕ) (x : Space) :
    compose ω δ M k L x = compose ω' δ M k L x := by
  induction L generalizing N with
  | nil => rfl
  | cons s L ih =>
    rw [compose_cons, compose_cons, ih hL.tail (fun t ht => he t (.tail _ ht))]
    exact block_congr (hL.fit s List.mem_cons_self) (he s List.mem_cons_self) _ _

theorem level_congr (h : Run k N L)
    (he : ∀ s ∈ L, ∀ j, s.u < j → j ≤ s.v → ω j = ω' j)
    (δ : ℝ) (M : ℕ) (F : Space → ℝ) :
    level F ω δ M k L = level F ω' δ M k L := by
  funext x
  rw [level,level,Function.comp_apply,Function.comp_apply,h.compose_eq he]

theorem move (ω : ℕ → Coeff) (hL : Run k N L) (hδ : 0 ≤ δ)
    (M : ℕ) (hk : 0 < k) (x : Space) :
    ‖compose ω δ M k L x - x‖ ≤ 24 * (δ + 1 / (M : ℝ)^2) * 2^N := by
  induction L generalizing N with
  | nil => rw [compose_nil, sub_self, norm_zero]; positivity
  | cons s L ih =>
    have hs := hL.lt hk List.mem_cons_self
    have hv := hL.bounded s List.mem_cons_self
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show s.u + 1 ≤ N by omega)
    rw [pow_succ] at hpow
    let y := compose ω δ M k L x
    let b := δ + 1 / (M : ℝ)^2
    have hb : 0 ≤ b := by unfold b; positivity
    have h₁ := (norm_change_sub_le ω hδ M hk s y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv)
        (by positivity))
    have h₂ : ‖y - x‖ ≤ 12 * b * 2^N := by
      refine (ih hL.tail).trans ?_
      calc
        _ = 12 * b * (2^s.u * 2) := by unfold b; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [compose_cons]
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
      ((add_le_add h₁ h₂).trans_eq (by unfold b; ring))

theorem uniform (hL : Run k N L) (hF : Variation F N (48*δ))
    (hδ : 0 ≤ δ) (hsm : δ + 1/(M:ℝ)^2 ≤ 1/10000) (hk : 0 < k)
    (hn : n ≤ N) (hp : ∀ s ∈ L, n + layers k s ≤ s.v) (ω : ℕ → Coeff) :
    Variation (level F ω δ M k L) n (48*(δ+1/(M:ℝ)^2)) := by
  let b := δ + 1/(M:ℝ)^2
  have hb : 0 ≤ b := by unfold b; positivity
  have hi : Variation F N (variationCost b 0 0) := by
    refine hF.mono ?_
    rw [variationCost,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  induction L using List.reverseRecOn generalizing n with
  | nil =>
    have h := hi.skip hn hb le_rfl
    simpa only [variationCost,zero_mul,add_zero] using! h
  | append_singleton L s ih =>
    have hm := hL.sublist (List.sublist_append_left L [s])
    have hv := hL.bounded s (by simp)
    have ho (t) (ht : t ∈ L) : s.v + layers k t ≤ t.v :=
      (Nat.add_le_add_right ((List.pairwise_append.mp hL.ordered).2.2 t ht s
        List.mem_cons_self) _).trans (hm.fit _ ht)
    have h : Variation (level F ω δ M k L) s.v (variationCost b 0 0) := by
      simpa only [variationCost,zero_mul,add_zero] using ih hm hv ho
    have ha : amplitude δ M k s ≤ b := by
      unfold amplitude b
      split
      · exact (div_le_self hδ (by exact_mod_cast hk)).trans (le_add_of_nonneg_right (by positivity))
      exact le_add_of_nonneg_left hδ
    have hn' := hp s (by simp)
    have hb' : b ≤ 1/10000 := hsm
    have hw := h.waves (by omega : layers k s ≤ s.v) hb le_rfl
      (amplitude_nonneg hδ M k s) ha (by linarith only [ha,hb']) ω
    rw [level_last]
    simpa only [variationCost,zero_mul,add_zero] using
      hw.skip (by omega : n ≤ s.v-layers k s) hb le_rfl

theorem before (hL : Run k N (P ++ s::T)) (hF : Variation F N (48*δ))
    (hδ : 0 ≤ δ) (hsm : δ + 1/(M:ℝ)^2 ≤ 1/10000) (hk : 0 < k)
    (ω : ℕ → Coeff) :
    Variation (level F ω δ M k P) s.v (48*(δ+1/(M:ℝ)^2)) := by
  have h := hL.sublist (List.sublist_append_left _ _)
  refine h.uniform hF hδ hsm hk (hL.bounded s (by simp)) ?_ ω
  exact fun t ht => (Nat.add_le_add_right
    ((List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self) _).trans (h.fit _ ht)

end Run

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

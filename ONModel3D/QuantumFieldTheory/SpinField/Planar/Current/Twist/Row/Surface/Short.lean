module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Run

/-! A short block uses a single wave at its upper end. Reserve
twenty unsampled levels after that wave, so its amplitude can be
fixed independently of the number of trials inside the block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Short

open NonGaussian Budget Height Height.Wave

abbrev strength (M : ℕ) := 1/(M:ℝ)^2
abbrev small (M : ℕ) := strength M / 1000000

variable {X : ℕ → ℝ} {η : ℝ} {k₀ k J N M : ℕ} {s : Segment}
    {L P T : List Segment} {F : Space → ℝ}

theorem positive (hM : 1000 ≤ M) : 0 < strength M := by
  have : 0 < M := by omega
  unfold strength
  positivity

theorem bound (hM : 1000 ≤ M) : small M + strength M ≤ 1/10000 := by
  have ht : (1000:ℝ) ≤ M := by exact_mod_cast hM
  have he : strength M ≤ 1/1000^2 := one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_left₀ (by norm_num) ht 2)
  unfold small
  linarith

private theorem skipped {a : ℝ} {v n : ℕ} (h : Variation F (v+n) a) :
    Variation F v (a / 2^n) := by
  induction n generalizing a with
  | zero => simpa using h
  | succ n ih =>
    rw [show a / (2:ℝ)^(n+1) = (a/2)/2^n by rw [pow_succ]; ring]
    exact ih h.half

theorem before (hL : Admissible X η k₀ k J N L) (hF : Variation F N (48 * small M))
    (hk₀ : M+20 ≤ k₀) (hk : 0 < k) (hM : 1000 ≤ M)
    (hl : ∀ e ∈ L, e.long = false) (e : Segment) (he : e ∈ L) (ω : ℕ → Coeff) :
    Variation (level F ω (small M) M k (Experiment.past L e)) e.v (strength M/10000) := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp he
  have h := Run.of_admissible hL (by omega) hk
  rw [h.past_eq hk]
  have hpos := positive hM
  have hv := hL.bounded e (by simp)
  have ha (t) (ht : t ∈ p) : e.v + 20 + layers k t ≤ t.v := by
    have hv' := (List.pairwise_append.mp h.ordered).2.2 t ht e List.mem_cons_self
    have ht' := List.mem_append_left (e::q) ht
    have hs := hL.valid t ht'
    simp [Segment.Valid,layers,hl t ht'] at hs ⊢
    omega
  cases p with
  | nil =>
    change Variation F e.v _
    have hu : Variation F N (variationCost (small M) 0 0) := by simpa [variationCost] using hF
    have hd := hu.skip hv (by unfold small; positivity) le_rfl
    refine hd.mono ?_
    simp only [variationCost,zero_mul,add_zero,small]
    linarith
  | cons t p =>
    have hh := h.sublist (List.sublist_append_left _ _)
    have hn := (Nat.le_add_right _ _).trans ((ha t List.mem_cons_self).trans
      (hh.bounded t List.mem_cons_self))
    have ht := hh.uniform hF (by unfold small; positivity) (bound hM) hk hn ha ω
    refine (skipped ht).mono ?_
    change 48*(small M + strength M)/(2:ℝ)^20 ≤ _
    unfold small
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Short

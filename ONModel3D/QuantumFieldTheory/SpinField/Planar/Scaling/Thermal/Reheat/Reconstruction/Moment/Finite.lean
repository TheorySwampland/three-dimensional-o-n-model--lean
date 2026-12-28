module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Energy

/-! A test of a finite initial sequence and one auxiliary reading.
All differences are taken before the passage to the limiting law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Filter
open scoped Topology

def fit (q : ℕ → ℝ) (α p : ℝ) (k : ℕ) := (q k - p) / weight (4*α) k

def Pass (q : ℕ → ℝ) (p α D c ε : ℝ) (J N : ℕ) : Prop :=
  c < p ∧ variation (fit q α p) N 0 0 < D + ε ∧
  ∀ k ∈ Finset.Icc J N, |step (fit q α p) 0 k| < ε

def Weak (q : ℕ → ℝ) (p α D c ε : ℝ) (J N : ℕ) : Prop :=
  c ≤ p ∧ variation (fit q α p) N 0 0 ≤ D + ε ∧
  ∀ k ∈ Finset.Icc J N, |step (fit q α p) 0 k| ≤ ε

variable {ι : Type*} {L : Filter ι} {Q : ι → ℕ → ℝ} {q : ℕ → ℝ}
  {P : ι → ℝ} {p α D c ε : ℝ} {J N : ℕ}

theorem fit_limit (hq : ∀ k, Tendsto (fun i => Q i k) L (𝓝 (q k)))
    (hp : Tendsto P L (𝓝 p)) (α : ℝ) (j k : ℕ) :
    Tendsto (fun i => step (fit (Q i) α (P i)) j k) L (𝓝 (step (fit q α p) j k)) := by
  induction k generalizing j with
  | zero => exact ((hq j).sub hp).div_const _
  | succ k ih =>
    simp only [next]
    exact (ih j).sub (ih (j+1))

theorem variation_limit (hq : ∀ k, Tendsto (fun i => Q i k) L (𝓝 (q k)))
    (hp : Tendsto P L (𝓝 p)) (α : ℝ) (n j k : ℕ) :
    Tendsto (fun i => variation (fit (Q i) α (P i)) n j k) L
      (𝓝 (variation (fit q α p) n j k)) := by
  induction n generalizing j k with
  | zero => exact (fit_limit hq hp α j k).abs
  | succ n ih => exact (ih (j+1) k).add (ih j (k+1))

theorem Pass.eventually (h : Pass q p α D c ε J N)
    (hq : ∀ k, Tendsto (fun i => Q i k) L (𝓝 (q k))) (hp : Tendsto P L (𝓝 p)) :
    ∀ᶠ i in L, Pass (Q i) (P i) α D c ε J N :=
  (hp.eventually_const_lt h.1).and
    (((variation_limit hq hp α N 0 0).eventually (gt_mem_nhds h.2.1)).and
      ((eventually_all_finset _).mpr fun k hk =>
        (fit_limit hq hp α 0 k).abs.eventually (gt_mem_nhds (h.2.2 k hk))))

theorem weak_of_frequently (hq : ∀ k, Tendsto (fun i => Q i k) L (𝓝 (q k)))
    (hp : Tendsto P L (𝓝 p)) (h : ∃ᶠ i in L, Pass (Q i) (P i) α D c ε J N) :
    Weak q p α D c ε J N :=
  ⟨ge_of_tendsto_of_frequently hp (h.mono fun _ hi => hi.1.le),
    le_of_tendsto_of_frequently (variation_limit hq hp α N 0 0) (h.mono fun _ hi => hi.2.1.le),
    fun k hk => le_of_tendsto_of_frequently (fit_limit hq hp α 0 k).abs
      (h.mono fun _ hi => (hi.2.2 k hk).le)⟩

theorem variation_point (s : ℕ → ℝ) {k N : ℕ} (h : k ≤ N) :
    |s k| ≤ variation s N 0 0 := by
  have h₁ (j n : ℕ) : variation s n j 0 ≤ variation s (n+j) 0 0 := by
    induction j generalizing n with
    | zero => exact le_rfl
    | succ j ih =>
      rw [show n + (j+1) = (n+1)+j by omega]
      exact (le_add_of_nonneg_right (nonneg s n j 1)).trans (ih (n+1))
  have ht := h₁ k 0
  rw [zero_add] at ht
  exact ht.trans (monotone s 0 0 h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end

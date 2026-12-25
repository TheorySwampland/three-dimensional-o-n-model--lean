module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Result

/-! Smooth labels are free: a label of small deficit multiplies the mass of every table by its
response up to a small relative error, replica/coefficient.md (1). The deficits of the smooth
sources of a fixed smaller scale are small at the end of a still interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window unit unit_nonneg)
open Combine (IsShell Still Step)
open Threshold (BoundaryState)
open Ratio (relative IsSource wave)
open Ratio.Far (seed level)
open Ratio.Trace (slide)
open Decay.Graph.State (mass two deficit)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W f : Window} {P : Multiset Window}

/-- Two copies of a label of small deficit. -/
theorem free_two (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hP : ∀ g ∈ P, 0 ≤ g) {e : ℝ} (he : 0 ≤ e) (hd : (P.card + 1) * deficit i j ν W f f ≤ e ^ 2)
    (ht : e ≤ two i j ν f W) :
    (two i j ν f W - e) ^ 2 * mass i j ν W P ≤ mass i j ν W (f ::ₘ f ::ₘ P) := by
  have hfP : ∀ g ∈ f ::ₘ P, 0 ≤ g := Multiset.forall_mem_cons.mpr ⟨hf, hP⟩
  have hd0 := Decay.Graph.State.deficit_nonneg h hij W hf hf
  have hm0 := mass_nonneg h hij hW hP
  have hm1 := mass_nonneg h hij hW hfP
  have hm2 := mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hf, hfP⟩)
  have hs1 : √(P.card * deficit i j ν W f f) ≤ e := Real.sqrt_le_iff.mpr ⟨he, by nlinarith⟩
  have hs2 : √((f ::ₘ P).card * deficit i j ν W f f) ≤ e := by
    rw [Multiset.card_cons, Nat.cast_succ]
    exact Real.sqrt_le_iff.mpr ⟨he, hd⟩
  rcases hm0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hm2
  have h1 := (abs_le.mp (Decay.Graph.State.mass_error h hij hW hf hP h0).2).1
  have h1' : (two i j ν f W - e) * mass i j ν W P ≤ mass i j ν W (f ::ₘ P) := by
    have := (le_div_iff₀ h0).mp (show two i j ν f W - e ≤ mass i j ν W (f ::ₘ P) / mass i j ν W P by
      linarith)
    linarith
  rcases hm1.eq_or_lt with h2 | h2
  · have : (two i j ν f W - e) * mass i j ν W P ≤ 0 := h2 ▸ h1'
    have h3 : two i j ν f W - e = 0 := by
      have := nonpos_of_mul_nonpos_left this h0
      linarith
    rw [h3]
    simpa using hm2
  have h4 := (abs_le.mp (Decay.Graph.State.mass_error h hij hW hf hfP h2).2).1
  have h4' : (two i j ν f W - e) * mass i j ν W (f ::ₘ P) ≤ mass i j ν W (f ::ₘ f ::ₘ P) := by
    have := (le_div_iff₀ h2).mp (show two i j ν f W - e ≤
      mass i j ν W (f ::ₘ f ::ₘ P) / mass i j ν W (f ::ₘ P) by linarith)
    linarith
  calc _ = (two i j ν f W - e) * ((two i j ν f W - e) * mass i j ν W P) := by ring
    _ ≤ (two i j ν f W - e) * mass i j ν W (f ::ₘ P) :=
        mul_le_mul_of_nonneg_left h1' (by linarith)
    _ ≤ _ := h4'

/-- Two copies of any label cost at most the square of its response. -/
theorem two_copies_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (hf : 0 ≤ f) :
    mass i j ν W {f, f} ≤ two i j ν f W ^ 2 := by
  have h0 : ∀ g ∈ (0 : Multiset Window), 0 ≤ g := by simp
  have h1 := mass_cons_le h hij hW hf (Multiset.forall_mem_cons.mpr ⟨hf, h0⟩)
  have h2 := mass_cons_le h hij hW hf h0
  have ht : 0 ≤ two i j ν f W := by
    have := mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hf, h0⟩)
    rwa [Multiset.cons_zero, mass_one] at this
  rw [Multiset.cons_zero, mass_zero, mul_one] at h2
  rw [Multiset.insert_eq_cons, sq]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ht)
  exact h2

/-- A still interval stays still, with a larger constant, from a fixed number of earlier scales. -/
theorem still_back (hp : Ratio.Positive i j ν) (hs : Step i j ν) (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ j₀, ∀ m ≥ j₀ + k, ∀ n ≥ m, Still i j ν (κ / 6) m n → Still i j ν κ (m - k) n := by
  obtain ⟨j₀, hj⟩ := Combine.short hp hs k (by positivity : 0 < κ / 6)
  refine ⟨j₀, fun m hm n hn hst l hl hl' p hpa => ?_⟩
  have hpa' : IsSource p (2 ^ m / 1000) :=
    hpa.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos (Nat.sub_le m k)))
  rcases le_total l m with h₁ | h₁
  · have h₂ := hj (m - k) (by omega) (m - k) le_rfl (l - (m - k)) (by omega) p hpa
    rw [Nat.add_sub_cancel' hl] at h₂
    linarith
  · have h₂ := Combine.triangle_le hp hpa.nonneg (wave m - wave (m - k)) (wave l - wave (m - k))
    rw [sub_sub_sub_cancel_right] at h₂
    have h₃ := hj (m - k) (by omega) (m - k) le_rfl k le_rfl p hpa
    rw [Nat.sub_add_cancel (by omega)] at h₃
    have h₄ := hst l h₁ hl' p hpa'
    linarith

/-- The deficits of the translates of the smooth source of a smaller scale. -/
theorem quiet_lower (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) {a b C : ℝ} (ha : 0 < a) (k A : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, Still i j ν κ m n →
      ∀ W, IsShell i j ν a b C (2 ^ n) W → ∀ y ∈ box (A * 2 ^ m),
        deficit i j ν W (slide y (seed (2 ^ (m - k) / 1000))) (slide y (seed (2 ^ (m - k) / 1000)))
          ≤ K := by
  obtain ⟨μ, e, hμ, -, hs, -⟩ := Triangle.costs h hij
  have hp := Product.positive hij h
  obtain ⟨κ', hκ', M, m₀, hQ⟩ := Far.quiet hN h hij hq a b C ha (A * 2 ^ k) K hK
  obtain ⟨j₀, hj⟩ := still_back hp ⟨μ, hμ.summable, hs⟩ k hκ'
  refine ⟨κ' / 6, by positivity, M, j₀ + k + m₀ + k, fun m hm n hn hst W hW y hy => ?_⟩
  have h1 := hj m (by omega) n (by omega) hst
  have hy' : y ∈ box (A * 2 ^ k * 2 ^ (m - k)) := by
    rwa [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have h2 := hQ (m - k) (by omega) n (by omega) h1 W hW y hy'
  have h3 := Far.defect_swap (i := i) (j := j) (ν := ν) (slide y (seed (2 ^ (m - k) / 1000))) W
  exact h3.symm.trans_le h2 |>.trans_eq' rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Third
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Family
import Mathlib.Tactic.Linarith

/-! The inputs of the low orders from the stopped quantities: the rows of the first and the
second replies are small when the tables frozen one step before the stop are small, and the
square function of the third order is paid by the fourth cumulants. positive/single.md, the
sections on the common stop and on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten MeasureTheory
open Report (Record)

section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {K m : ℕ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem keep_true {R C : Type} {P : R → C → Prop} (h : ∀ x c, P x c) (M : Matrix R C ℝ) :
    keep P M = M := by
  refine Matrix.ext fun x c => ?_
  simp only [keep, of_apply, h, ite_true]

/-- The rows of the first replies are small as long as the frozen second cumulants are. -/
theorem rowOne_small (h : Observed F step start γ δ₁ δ₂ l N) {t : ℕ} (ht : t ≤ F.τ)
    (ht' : F.τ ≤ t + 1) {b d : ℝ}
    (hb : root (fun u => norm 4 ((F.cut t ht).frozenTwo fun x => start x u)) ≤ b)
    (hd : errOne F m δ₁ l N (fun _ => True) ≤ d) (u : Fin m) :
    norm 4 (F.rowOne fun x => start x u) ≤ √2 * √l * b + d := by
  have h1 := rowOne_before (s := fun x => start x u) ht ht' h
    (fun x u' y h1 => h.sweep.order x u' y u h1) fun _ => True
  rw [phaseMean_root h.nonneg, ← mul_assoc] at h1
  simp only [keep_true (P := fun (_ : Fin K) (_ : V) => True) fun _ _ => trivial,
    keep_true (P := fun (_ _ : V) => True) fun _ _ => trivial] at h1
  have h2 := mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
  have h3 : norm 2 (keep (fun (k : Fin K) x => True ∧ k.val < start x u ∧ k.val < F.τ)
      (Matrix.of δ₁)) ≤ norm 2 (keep (fun (k : Fin K) x => True ∧ k.val < F.τ) (Matrix.of δ₁)) :=
    norm_two_le fun k x => by
      simp only [keep, of_apply]
      by_cases h5 : k.val < start x u <;> by_cases h6 : k.val < F.τ <;> simp [h5, h6]
  rw [errOne] at hd
  linarith

/-- The rows of the second replies are small as long as the frozen third cumulants are. -/
theorem rowTwo_small (h : Observed F step start γ δ₁ δ₂ l N) {t : ℕ} (ht : t ≤ F.τ)
    (ht' : F.τ ≤ t + 1) {b d : ℝ}
    (hb : root (fun u => norm 4 ((F.cut t ht).frozenThree fun x => start x u)) ≤ b)
    (hd : errTwo F m δ₂ l N (fun _ => True) ≤ d) (u : Fin m) :
    norm 4 (F.rowTwo fun x => start x u) ≤ √2 * √l * b + d := by
  have h1 := rowTwo_before (s := fun x => start x u) ht ht' h
    (fun x u' y h1 => h.sweep.order x u' y u h1) fun _ => True
  rw [phaseMean_root h.nonneg, ← mul_assoc] at h1
  simp only [keep_true (P := fun (_ : Fin K) (_ : V × V) => True) fun _ _ => trivial,
    keep_true (P := fun (_ : V) (_ : V × V) => True) fun _ _ => trivial] at h1
  have h2 := mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
  have h3 : norm 2 (keep (fun (k : Fin K) (c : V × V) => True ∧
      k.val < min (start c.1 u) (start c.2 u) ∧ k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) ≤
      norm 2 (keep (fun (k : Fin K) (c : V × V) => True ∧ k.val < F.τ)
        (Matrix.of fun k c => δ₂ k c.1 c.2)) :=
    norm_two_le fun k c => by
      simp only [keep, of_apply]
      by_cases h5 : k.val < min (start c.1 u) (start c.2 u) <;> by_cases h6 : k.val < F.τ <;>
        simp [h5, h6]
  rw [errTwo] at hd
  linarith

end Rows

namespace Stop

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype V] [DecidableEq V] {K : ℕ}
  {T : Walk μ K} (S : Stop T) {Q : V → Ω → ℝ}

/-- The fourth cumulants at the observed sites before the ends of the three free slots. -/
def fourRows (Q : V → Ω → ℝ) (a : Fin K → V) (γ : Fin K → Record K → ℝ) (ξ : Record K) (s : V → ℕ) :
    Matrix (Fin K × V) (V × V) ℝ := Matrix.of fun p c =>
  if p.1.val < min (s p.2) (min (s c.1) (s c.2)) then
    upTo (S.time ξ) p.1 (γ p.1 ξ) * cumulantAt T Q p.1.val ξ (Fin.cons (a p.1) ![p.2,c.1,c.2]) else 0

/-- The replies of the third order to the drift. -/
def thirdRows (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ) (ξ : Record K) :
    Matrix (Fin K × V) (V × V) ℝ := Matrix.of fun p c =>
  upTo (S.time ξ) p.1 (driftAt T Q v p.1 ξ ![p.2,c.1,c.2])

/-- The square function of the third order. -/
theorem rowsThree_le (hQ : ∀ x, Walk.Tame μ (Q x)) {a : Fin K → V} {γ : Fin K → Record K → ℝ}
    {v : Fin K → Record K → Ω → ℝ} (hv : ∀ k ξ, Walk.Tame μ (v k ξ))
    (hs : ∀ k ξ ω, T.signal k ξ ω = γ k ξ * Q (a k) ω + v k ξ ω) (I : V → Prop) (s : V → ℕ)
    (ξ : Record K) : norm 2 (keep (fun p _ => I p.2) (rowsThree (S.path hQ ξ) s)) ≤
      2 * norm 2 (keep (fun p _ => I p.2) (S.fourRows Q a γ ξ s)) +
        2 * norm 2 (keep (fun p _ => I p.2) (S.thirdRows Q v ξ)) := by
  let M := keep (fun (p : Fin K × V) (_ : V × V) => I p.2) (S.fourRows Q a γ ξ s)
  let M' : Matrix (Fin K × V) (V × V) ℝ := Matrix.of fun p c =>
    if p.1.val < min (s p.2) (min (s c.1) (s c.2)) then
      keep (fun (p : Fin K × V) (_ : V × V) => I p.2) (S.thirdRows Q v ξ) p c else 0
  have h1 : norm 2 M' ≤ norm 2 (keep (fun p _ => I p.2) (S.thirdRows Q v ξ)) :=
    norm_two_le fun p c => by
      simp only [M', of_apply]
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  have h2 := Schatten.norm_smul (p := 2) (by norm_num) 2 (M + M')
  have h3 := Schatten.norm_add_le (p := 2) (by norm_num) M M'
  rw [abs_two] at h2
  have h4 : norm 2 (keep (fun p _ => I p.2) (rowsThree (S.path hQ ξ) s)) ≤
      norm 2 ((2:ℝ) • (M + M')) := norm_two_le fun p c => by
    simp only [keep, M, M', fourRows, of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      rowsThree, coefThree, Flow.on]
    have h5 : |(S.path hQ ξ).θ p.1| ≤ 2 := by
      change |upTo (S.time ξ) p.1 (T.strength p.1 ξ)| ≤ 2
      by_cases hk : p.1.val < S.time ξ
      · rw [upTo_of_lt hk]; exact strength_le (S.small ξ p.1 hk)
      · rw [upTo_of_ge hk, abs_zero]; norm_num
    have h6 : (S.path hQ ξ).third p.1 p.2 c.1 c.2 = upTo (S.time ξ) p.1 (γ p.1 ξ) *
        cumulantAt T Q p.1.val ξ (Fin.cons (a p.1) ![p.2,c.1,c.2]) +
          S.thirdRows Q v ξ p c := upTo_split (n := 3) hQ (fun k => hv k ξ) (S.good ξ)
      (fun k => hs k ξ) p.1 ![p.2,c.1,c.2]
    rw [h6]
    by_cases h7 : I p.2
    · simp only [h7, ite_true]
      by_cases h8 : p.1.val < s p.2 <;> by_cases h9 : p.1.val < s c.1 <;>
        by_cases h10 : p.1.val < s c.2 <;> by_cases h11 : p.1.val < (S.path hQ ξ).τ <;>
          simp only [lt_min_iff, h8, h9, h10, h11, and_self, and_true, and_false,
            ite_true, ite_false, one_mul, mul_zero, zero_mul, add_zero, abs_zero, le_refl]
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      · exact abs_nonneg _
    · simp only [h7, ite_false, ite_self, add_zero, mul_zero, le_refl]
  exact h4.trans (h2.le.trans (by linarith))

end Stop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end

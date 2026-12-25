module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.End
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Fourth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The matrices of the first and the second order in the drift and the noise of the tables,
with an own end and a weight for every column: one restricted slot, and the fourth sums over the
cells of a slot. See positive/insert.md, the low matrices and (3), and positive/pinch.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V n τ : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype τ]
  {K m N : ℕ} {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {γ : Fin K → ℝ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

/-- The rows of the first order against columns with ends and weights. -/
def endOne (F : Flow V K) (e : n → ℕ) (c : n → ℝ) (p : n → V) : Matrix (Fin K) n ℝ :=
  Matrix.of fun k a => if k.val < e a ∧ k.val < F.τ then c a * (F.θ k * F.first k (p a)) else 0

/-- The rows of the second order against columns with ends and weights. -/
def endTwo (F : Flow V K) (e : n → ℕ) (c : n → ℝ) (p : n → V × V) : Matrix (Fin K) n ℝ :=
  Matrix.of fun k a => if k.val < e a ∧ k.val < F.τ then
    c a * (F.θ k * F.second k (p a).1 (p a).2) else 0

theorem endOne_le (h : Observed F step start γ δ₁ δ₂ l N) (e : n → ℕ) (c : n → ℝ) (p : n → V)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a) u) (I : V → Prop) :
    norm 4 (keep (fun _ a => I (p a)) (endOne F e c p)) ≤ √2 * √l * root (fun u =>
      norm 4 (keep (fun _ y => I y) (F.frozenTwo fun x => start x u))) + errOne F m δ₁ l N I := by
  have h1 := endRows_le (Z := Unit) (C := V) (τ := Unit) step start h.sweep.before h.short h.nonneg
    h.gain h.strength (fun k => Matrix.of fun q x => F.two k q.1 x) (fun k _ x => δ₁ k x)
    (fun q => q.1.val < F.τ) (s := F.τ) (fun _ hq => hq) e c p hc
    (fun u => (F.frozenTwo fun x => start x u).submatrix Prod.fst id)
    (fun x u z a hz ha => by
      have h2 := he x u a hz
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (start (p a) u)) F.τ = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha
        omega
      simp only [Flow.frozenTwo, submatrix_apply, of_apply, id, h4]) (fun _ _ x => I x) (o := 1)
    (fun _ _ J _ => (card_le_univ J).trans (by simp)) (norm_nonneg 2 (keep (fun (k : Fin K) x =>
      I x ∧ k.val < F.τ) (Matrix.of δ₁))) (by
        rw [univ_unique, sum_singleton]
        exact pow_le_pow_left₀ (norm_nonneg 2 _) (Insert.norm_rows (Equiv.prodPUnit (Fin K))
          (keep (fun (k : Fin K) x => I x ∧ k.val < F.τ) (Matrix.of δ₁)) 2).le 4)
  rw [direct_unit] at h1
  simp only [phaseMean, direct_unit] at h1
  have e1 := Insert.norm_rows (Equiv.prodPUnit (Fin K)) (keep (fun _ a => I (p a)) (endOne F e c p)) 4
  have e2 (u : Fin m) := Insert.norm_rows (Equiv.prodPUnit V)
    (keep (fun _ y => I y) (F.frozenTwo fun x => start x u)) 4
  have e3 : keep (fun (_ : Fin K × Unit) a => I (p a)) (endRows step F.θ γ
      (fun k => Matrix.of fun q x => F.two k q.1 x) (fun k _ x => δ₁ k x) (fun q => q.1.val < F.τ)
        e c p) = (keep (fun _ a => I (p a)) (endOne F e c p)).submatrix (Equiv.prodPUnit (Fin K)) id := by
    refine Matrix.ext fun q a => ?_
    simp only [keep, endRows, endOne, submatrix_apply, of_apply, id, h.first, Equiv.prodPUnit_apply]
  rw [e3, e1] at h1
  refine h1.trans (le_of_eq ?_)
  rw [errOne, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · rw [Real.sqrt_mul h.nonneg, mul_assoc]
    simp only [root, ← e2]
    rfl
  · simp only [moveTwo, Fintype.sum_prod_type, univ_unique, sum_singleton, Nat.cast_one, one_mul,
      of_apply]

theorem endTwo_le (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric) (e : n → ℕ)
    (c : n → ℝ) (p : n → V × V) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a).1 u ∧ start x u ≤ start (p a).2 u)
    (I : V → Prop) : norm 4 (keep (fun _ a => I (p a).1) (endTwo F e c p)) ≤
      √2 * √l * (gapThree F start I + startThree F I) + errTwo F m δ₂ l N I := by
  have h1 := endRows_le (Z := Unit) (C := V × V) (τ := Unit) step start h.sweep.before h.short
    h.nonneg h.gain h.strength (fun k => Matrix.of fun q x => F.three k q.1 x.1 x.2)
    (fun k _ x => δ₂ k x.1 x.2)
    (fun q => q.1.val < F.τ) (s := F.τ) (fun _ hq => hq) e c p hc
    (fun u => (F.frozenThree fun x => start x u).submatrix Prod.fst id)
    (fun x u z a hz ha => by
      have h2 := he x u a hz
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (min (start (p a).1 u) (start (p a).2 u))) F.τ = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha
        omega
      simp only [Flow.frozenThree, submatrix_apply, of_apply, id, h4]) (fun _ _ x => I x.1) (o := 1)
    (fun _ _ J _ => (card_le_univ J).trans (by simp)) (norm_nonneg 2 (keep (fun (k : Fin K)
      (x : V × V) => I x.1 ∧ k.val < F.τ) (Matrix.of fun k x => δ₂ k x.1 x.2))) (by
        rw [univ_unique, sum_singleton]
        exact pow_le_pow_left₀ (norm_nonneg 2 _) (Insert.norm_rows (Equiv.prodPUnit (Fin K))
          (keep (fun (k : Fin K) (x : V × V) => I x.1 ∧ k.val < F.τ)
            (Matrix.of fun k x => δ₂ k x.1 x.2)) 2).le 4)
  rw [direct_unit] at h1
  simp only [phaseMean, direct_unit] at h1
  have e1 := Insert.norm_rows (Equiv.prodPUnit (Fin K))
    (keep (fun _ a => I (p a).1) (endTwo F e c p)) 4
  have e2 (u : Fin m) := Insert.norm_rows (Equiv.prodPUnit V)
    (keep (fun _ x => I x.1) (F.frozenThree fun x => start x u)) 4
  have e3 : keep (fun (_ : Fin K × Unit) a => I (p a).1) (endRows step F.θ γ
      (fun k => Matrix.of fun q x => F.three k q.1 x.1 x.2) (fun k _ x => δ₂ k x.1 x.2)
        (fun q => q.1.val < F.τ) e c p) =
      (keep (fun _ a => I (p a).1) (endTwo F e c p)).submatrix (Equiv.prodPUnit (Fin K)) id := by
    refine Matrix.ext fun q a => ?_
    simp only [keep, endRows, endTwo, submatrix_apply, of_apply, id, h.second, Equiv.prodPUnit_apply]
  rw [e3, e1] at h1
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (root_three_le hF start I)
    (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l))
  rw [errTwo, ← add_assoc]
  refine add_le_add (add_le_add (le_trans (le_of_eq ?_) h2) (le_of_eq ?_)) le_rfl
  · rw [Real.sqrt_mul h.nonneg, mul_assoc]
    simp only [root, ← e2]
    rfl
  · simp only [moveThree, Fintype.sum_prod_type, univ_unique, sum_singleton, Nat.cast_one, one_mul,
      of_apply]

/-- The fourth sums of the rows of the first order over cells of the slot. -/
theorem endOne_sum (h : Observed F step start γ δ₁ δ₂ l N) (e : n → ℕ) (c : n → ℝ) (p : n → V)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a) u) (I : τ → V → Prop) :
    ∑ t, norm 4 (keep (fun _ a => I t (p a)) (endOne F e c p)) ^ 4 ≤
      (√2 * √l * quad (fun t => root fun u => norm 4 (keep (fun _ y => I t y)
        (F.frozenTwo fun x => start x u))) + quad fun t => errOne F m δ₁ l N (I t)) ^ 4 := by
  rw [← quad_pow]
  refine pow_le_pow_left₀ (quad_nonneg _) ?_ 4
  have hL := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  refine (quad_mono (fun t => norm_nonneg 4 _) fun t => endOne_le h e c p hc he (I t)).trans ?_
  exact (quad_add_le _ _).trans (add_le_add (quad_smul hL _).le le_rfl)

/-- The fourth sums of the rows of the second order over cells of the first slot. -/
theorem endTwo_sum (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric) (e : n → ℕ)
    (c : n → ℝ) (p : n → V × V) (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1)
    (he : ∀ x u a, (step (x,u)).val < e a → start x u ≤ start (p a).1 u ∧ start x u ≤ start (p a).2 u)
    (I : τ → V → Prop) : ∑ t, norm 4 (keep (fun _ a => I t (p a).1) (endTwo F e c p)) ^ 4 ≤
      (√2 * √l * (quad (fun t => gapThree F start (I t)) + quad fun t => startThree F (I t)) +
        quad fun t => errTwo F m δ₂ l N (I t)) ^ 4 := by
  rw [← quad_pow]
  refine pow_le_pow_left₀ (quad_nonneg _) ?_ 4
  have hL := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  refine (quad_mono (fun t => norm_nonneg 4 _) fun t => endTwo_le h hF e c p hc he (I t)).trans ?_
  refine (quad_add_le _ _).trans (add_le_add ((quad_smul hL _).le.trans ?_) le_rfl)
  exact mul_le_mul_of_nonneg_left (quad_add_le _ _) hL

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end

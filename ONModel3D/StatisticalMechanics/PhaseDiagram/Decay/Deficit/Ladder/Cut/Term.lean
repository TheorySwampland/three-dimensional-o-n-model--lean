module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Sum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Variation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A division of the time for a finite sum of drift terms. Every term has a cost on a set of
times which is a geometric mean of a local size and of the cost of the whole time, and the square
sums of the local sizes over the segments gain a power of the number of the segments. See
positive/insert.md (8), (9), the combination of the two estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within norm_within_le)

section Small

variable {O D O' D' : Type} [Fintype O] [Fintype D] [DecidableEq D] [Fintype O'] [Fintype D']
  [DecidableEq D'] {β : Type} [Fintype β] [DecidableEq β] {K : ℕ}

/-- The local sizes of a square summable matrix against another matrix, on a division which
refines the clock of the pair. -/
theorem adapted_small {time : O → ℕ} {time' : O' → ℕ} {X : Matrix O D ℝ} {Y : Matrix O' D' ℝ}
    {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : 0 < d) (h : norm 2 X * norm 4 Y ≤ d) {f : ℕ → β}
    (hf : ∀ i e, i ≤ e → e ≤ K → f i = f e →
      Row.tick (fun j (_ : Unit) => clock time time' X Y j) M (d^2) i () =
        Row.tick (fun j (_ : Unit) => clock time time' X Y j) M (d^2) e ()) :
    ∑ b, (norm 4 (within time (part K f b) X) * norm 4 (within time' (part K f b) Y)) ^ 2 ≤
      d^2 * (M:ℝ)^(-(1/3):ℝ) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hd2 : 0 < d^2 := by positivity
  have h1 := part_small (K := K) (f := f) (time := time) (time' := time') (X := X) (Y := Y)
    (δ := d^2/M) (by positivity) fun i e hi he hie =>
      Row.tick_le (x := fun j (_ : Unit) => clock time time' X Y j)
        (fun k _ => clock_nonneg time time' X Y k) hM hd2 ((clock_total time time' X Y K).trans
          (pow_le_pow_left₀ (mul_nonneg (norm_nonneg 2 _) (norm_nonneg 4 _)) h 2)) hi he (hf i e hi he hie)
  have h2 := product_sum (x := fun b => norm 2 (within time (part K f b) X))
    (y := fun b => norm 4 (within time' (part K f b) Y)) (δ := d^2/M) (by positivity)
    (part_two time f X) (part_four time' f Y) h1
  set S := ∑ b, (norm 2 (within time (part K f b) X) * norm 4 (within time' (part K f b) Y)) ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : S ≤ d^2 * (M:ℝ)^(-(1/3):ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h2.trans ?_)
    have h4 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg 2 X) (norm_nonneg 4 Y)) h 4
    have h5 : ((M:ℝ)^(-(1/3):ℝ))^3 = (M:ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM'.le, ← Real.rpow_neg_one]
      congr 1; norm_num
    calc _ ≤ d^4 * (d^2/M) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [mul_pow, h5, div_eq_mul_inv]; ring
  refine le_trans (sum_le_sum fun b _ => ?_) h3
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _)) (mul_le_mul_of_nonneg_right
    (norm_four_le_two _) (norm_nonneg 4 _)) 2

/-- The local sizes of a matrix with small fourth sums over a fixed division. -/
theorem fixed_small {α : Type} [Fintype α] [DecidableEq α] {time : O → ℕ} {time' : O' → ℕ}
    {X : Matrix O D ℝ} {Y : Matrix O' D' ℝ} {f : ℕ → β} {g : ℕ → α} (h : ∀ i j, f i = f j → g i = g j)
    {a : ℝ} (hX : ∑ t, norm 4 (rowPart (fun o => g (time o)) t X) ^ 4 ≤ a ^ 4) :
    ∑ b, (norm 4 (within time (part K f b) X) * norm 4 (within time' (part K f b) Y)) ^ 2 ≤
      (a * norm 4 Y) ^ 2 :=
  static_sum ((part_fixed time h X).trans hX) (part_four time' f Y)

end Small

/-- A term of the drift. The division `fixed M` belongs to all terms. -/
structure Term {Ω : Type} [Fintype Ω] (T : Schatten.Tree Ω) (K : ℕ) (R C : Type) [Fintype R]
    [Fintype C] [DecidableEq R] [DecidableEq C] {G : ℕ → ℕ} (fixed : ∀ M, ℕ → Fin (G M))
    (θ c₀ γ : ℝ) where
  drift : ℕ → Ω → Matrix R C ℝ
  clock : ℕ → Ω → ℝ
  /-- The cost of a set of times. -/
  size : Ω → Finset ℕ → ℝ
  /-- The cost of the whole time, which pays for the gain on the windows. -/
  full : Ω → ℝ
  known : ∀ k < K, T.Known k (clock k)
  clock_nonneg : ∀ k ω, 0 ≤ clock k ω
  size_nonneg : ∀ ω J, 0 ≤ size ω J
  full_nonneg : ∀ ω, 0 ≤ full ω
  splits : ∀ ω J, (∀ j ∈ J, j < K) →
    Row.Splits K (fun j => drift j ω) (· ∈ J) (c₀ * (size ω J ^ (1-θ) * full ω ^ θ))
  small : ∀ {M : ℕ}, 0 < M → ∀ {d : ℝ}, 0 < d → ∀ ω, full ω ≤ d → ∀ {q : ℕ} (f : ℕ → Fin q),
    (∀ i e, f i = f e → Row.tick clock M (d^2) i ω = Row.tick clock M (d^2) e ω ∧
      fixed M i = fixed M e) → ∑ b, size ω (part K f b) ^ 2 ≤ d^2 * (M:ℝ)^(-γ)

/-- The splitting of a sum of variations. -/
theorem splits_sum {K : ℕ} {R C ι : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Fintype ι] {G : ι → ℕ → Matrix R C ℝ} {P : ℕ → Prop} {c : ι → ℝ}
    (h : ∀ i, Row.Splits K (G i) P (c i)) : Row.Splits K (fun j => ∑ i, G i j) P (∑ i, c i) := by
  classical
  choose q A hA s U V h1 h2 h3 using h
  let e := (Fintype.equivFin (Σ i, Fin (q i))).symm
  refine ⟨_,fun b => A (e b).1 (e b).2,fun b => hA (e b).1 (e b).2,fun b => s (e b).1 (e b).2,
    fun b => U (e b).1 (e b).2,fun b => V (e b).1 (e b).2,fun b i => h1 _ _ i,fun j hj => ?_,?_⟩
  · have h4 := Equiv.sum_comp e fun a : Σ i, Fin (q i) =>
      @Row.timed R C (A a.1 a.2) (hA a.1 a.2) (s a.1 a.2) (U a.1 a.2) (V a.1 a.2) j
    rw [Fintype.sum_sigma] at h4
    refine Eq.trans ?_ h4.symm
    exact sum_congr rfl fun i _ => h2 i j hj
  · have h4 := Equiv.sum_comp e fun a : Σ i, Fin (q i) =>
      min (@top (A a.1 a.2) R (hA a.1 a.2) _ _ (U a.1 a.2) *
        @Schatten.norm (A a.1 a.2) C (hA a.1 a.2) _ _ 4 (V a.1 a.2))
        (@Schatten.norm (A a.1 a.2) R (hA a.1 a.2) _ _ 4 (U a.1 a.2) *
          @top (A a.1 a.2) C (hA a.1 a.2) _ _ (V a.1 a.2))
    rw [Fintype.sum_sigma] at h4
    refine (le_of_eq h4).trans ?_
    exact sum_le_sum fun i _ => h3 i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end

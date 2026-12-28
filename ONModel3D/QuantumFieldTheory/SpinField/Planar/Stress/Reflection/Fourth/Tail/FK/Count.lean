module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Definition
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Alignment counts with prescribed terminal signs

At each possible bond table the compatible assignments form either
the empty set or a translate of the assignments with identical terminal
signs. A second translation argument gives the lattice inequality.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

variable {V E : Type} [DecidableEq V] {x y : E → V} {M : Finset V}
    {τ ρ c : V → Bool} {b d : E → Bool}

def flip (ρ : V → Bool) : Equiv.Perm (V → Bool) where
  toFun b := fun i => ρ i ^^ b i
  invFun b := fun i => ρ i ^^ b i
  left_inv b := by funext i; dsimp only; cases b i <;> cases ρ i <;> rfl
  right_inv b := by funext i; dsimp only; cases b i <;> cases ρ i <;> rfl

def aligned (x y : E → V) (M : Finset V) (τ : V → Bool) (b : E → Bool) (c : V → Bool) : Prop :=
  ∀ e, b e = true → signPut M τ c (x e) = signPut M τ c (y e)

omit [DecidableEq V] in
theorem flip_flip (ρ c : V → Bool) : flip ρ (flip ρ c) = c :=
  (flip ρ).left_inv c

theorem aligned.mono (hc : aligned x y M τ b c) (hd : d ≤ b) : aligned x y M τ d c :=
  fun e he => hc e (top_unique ((show ⊤ = d e from he.symm).le.trans (hd e)))

theorem aligned.flip {a : V → Bool} (hc : aligned x y M τ b c)
    (ha : aligned x y M ρ b a) : aligned x y M (FK.flip τ ρ) b (FK.flip c a) := by
  have he (v : V) : signPut M (FK.flip τ ρ) (FK.flip c a) v =
      (signPut M τ c v ^^ signPut M ρ a v) := by
    by_cases h : v ∈ M <;> simp [signPut, h, FK.flip]
  intro e hb
  rw [he, he, hc e hb, ha e hb]

theorem aligned.sup (hb : aligned x y M τ b c) (hd : aligned x y M τ d c) :
    aligned x y M τ (b ⊔ d) c := by
  intro e he
  by_cases h : b e = true
  · exact hb e h
  · exact hd e (by simpa [Pi.sup_apply, Bool.eq_false_iff.mpr h] using he)

abbrev plus (V : Type) : V → Bool := fun _ => false

omit [DecidableEq V] in
theorem flip_self (ρ : V → Bool) : flip ρ ρ = plus V := by
  funext i
  simp [flip, plus]

omit [DecidableEq V] in
theorem flip_plus (ρ : V → Bool) : flip ρ (plus V) = ρ := by
  funext i
  simp [flip, plus]

variable [Fintype V]

def count (x y : E → V) (M : Finset V) (τ : V → Bool) (b : E → Bool) : ℝ :=
  ∑ c : V → Bool, if aligned x y M τ b c then 1 else 0

theorem count_nonneg (x y : E → V) (M : Finset V) (τ : V → Bool) (b : E → Bool) :
    0 ≤ count x y M τ b := Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem count_eq (hc : aligned x y M τ b c) :
    count x y M τ b = count x y M (plus V) b := by
  rw [count, count, ← Equiv.sum_comp (flip c)
    (fun a => if aligned x y M (plus V) b a then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : aligned x y M τ b a ↔ aligned x y M (plus V) b (flip c a) := by
    constructor
    · intro ha
      simpa only [flip_self] using hc.flip ha
    · intro ha
      simpa only [flip_plus, flip_flip] using hc.flip ha
  simp only [h]

theorem count_zero (hc : ¬∃ c, aligned x y M τ b c) : count x y M τ b = 0 :=
  Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => hc ⟨c, h⟩)

theorem count_le (x y : E → V) (M : Finset V) (τ : V → Bool) (b : E → Bool) :
    count x y M τ b ≤ count x y M (plus V) b := by
  by_cases h : ∃ c, aligned x y M τ b c
  · exact (count_eq h.choose_spec).le
  · rw [count_zero h]
    exact count_nonneg _ _ _ _ _

omit [DecidableEq V] [Fintype V] in
private theorem shift_cancel (ρ τ c : V → Bool) : flip (flip ρ c) (flip τ c) = flip ρ τ := by
  funext i
  simp only [flip, Equiv.coe_fn_mk]
  cases ρ i <;> cases τ i <;> cases c i <;> rfl

private theorem align_pairs (x y : E → V) (M : Finset V) (b d : E → Bool) (w : V → Bool) :
    (∑ c : V → Bool, (if aligned x y M (plus V) b c then (1 : ℝ) else 0) *
      (if aligned x y M (plus V) d (flip c w) then 1 else 0)) ≤
      ∑ c : V → Bool, (if aligned x y M (plus V) (b ⊓ d) w then (1 : ℝ) else 0) *
        (if aligned x y M (plus V) (b ⊔ d) c then 1 else 0) := by
  by_cases h : ∃ a, aligned x y M (plus V) b a ∧ aligned x y M (plus V) d (flip a w)
  · obtain ⟨a, ha, ha'⟩ := h
    have hw : aligned x y M (plus V) (b ⊓ d) w := by
      simpa only [flip_self, flip_flip] using
        (ha.mono (show b ⊓ d ≤ b from inf_le_left)).flip (ha'.mono inf_le_right)
    rw [← Equiv.sum_comp (flip a) (fun c =>
      (if aligned x y M (plus V) (b ⊓ d) w then (1 : ℝ) else 0) *
        (if aligned x y M (plus V) (b ⊔ d) c then 1 else 0))]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : aligned x y M (plus V) b c ∧ aligned x y M (plus V) d (flip c w)
    · have hu : aligned x y M (plus V) (b ⊔ d) (flip a c) := by
        apply aligned.sup
        · simpa only [flip_self] using ha.flip hc.1
        · simpa only [flip_self, shift_cancel] using ha'.flip hc.2
      simp [hw, hu, hc.1, hc.2]
    · split_ifs <;> norm_num
      grind
  · refine Finset.sum_le_sum fun c _ => ?_
    have hc : ¬(aligned x y M (plus V) b c ∧ aligned x y M (plus V) d (flip c w)) :=
      fun hh => h ⟨c, hh⟩
    split_ifs <;> norm_num <;> grind

theorem count_lattice (x y : E → V) (M : Finset V) (b d : E → Bool) :
    count x y M (plus V) b * count x y M (plus V) d ≤
      count x y M (plus V) (b ⊓ d) * count x y M (plus V) (b ⊔ d) := by
  unfold count
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext c
    rw [← Equiv.sum_comp (flip c)]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun w _ => align_pairs x y M b d w

theorem count_compare (x y : E → V) (M : Finset V) (τ : V → Bool) (b d : E → Bool) :
    count x y M τ b * count x y M (plus V) d ≤
      count x y M τ (b ⊓ d) * count x y M (plus V) (b ⊔ d) := by
  by_cases h : ∃ c, aligned x y M τ b c
  · rw [count_eq h.choose_spec, count_eq (h.choose_spec.mono (show b ⊓ d ≤ b from inf_le_left))]
    exact count_lattice _ _ _ _ _
  · rw [count_zero h, zero_mul]
    exact mul_nonneg (count_nonneg _ _ _ _ _) (count_nonneg _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end

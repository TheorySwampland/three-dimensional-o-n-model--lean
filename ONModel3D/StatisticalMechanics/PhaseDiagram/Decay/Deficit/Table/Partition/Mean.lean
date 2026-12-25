module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Means of Appell tables. All cumulants are removed, so the table has mean zero,
a change of the state gives the exponential of the difference of the cumulants, and in
the mean of a product every block meets more than one factor. slow/stratum.md,
slow/start.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Series
open Tensor (cumulant joint appell third corrected)

variable {Ω V J L : Type} [DecidableEq J] [DecidableEq L]

/-- A functional which is linear on the products of the family. -/
def Linear (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) : Prop :=
  ∀ (s : Finset (Finset J)) (c : Finset J → ℝ),
    E (fun ω => ∑ S ∈ s, (∏ i ∈ S, f i ω) * c S) = ∑ S ∈ s, E (fun ω => ∏ i ∈ S, f i ω) * c S

omit [DecidableEq J] in
theorem linear_integral [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} {w : Ω → ℝ}
    {f : J → Ω → ℝ} (h : ∀ S : Finset J, MeasureTheory.Integrable (fun ω => w ω * ∏ i ∈ S, f i ω) μ)
    (z : ℝ) : Linear (fun F => (∫ ω, w ω * F ω ∂μ) / z) f := by
  intro s c
  simp only [mul_sum, ← mul_assoc]
  rw [MeasureTheory.integral_finsetSum _ fun S _ => (h S).mul_const _, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [MeasureTheory.integral_mul_const]; ring

theorem Linear.comp {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f) {I : Type}
    (φ : I ↪ J) : Linear E (f ∘ φ) := by
  classical
  intro s c
  have e := h (s.image (Finset.map φ)) fun S => if k : ∃ T : Finset I, T.map φ = S then c k.choose else 0
  have k (S : Finset I) : (if k : ∃ T : Finset I, T.map φ = S.map φ then c k.choose else 0) = c S := by
    have k : ∃ T : Finset I, T.map φ = S.map φ := ⟨S, rfl⟩
    rw [dite_eq_left k, map_injective φ k.choose_spec]
  rw [sum_image fun _ _ _ _ h => map_injective φ h] at e
  simp only [sum_image fun _ _ _ _ h => map_injective φ h, k, prod_map] at e
  exact e

/-- The mean of a product of powers with fixed coefficients. -/
theorem mean_power {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f) (F : Series J ℝ)
    (B : Finset J) :
    E (fun ω => (power (fun i => f i ω) * F) B) = (moment E f * F) B := by
  refine .trans ?_ (h B.powerset fun S => F (B \ S))
  rfl

theorem mean_wick {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f) (k : Series J ℝ)
    (B : Finset J) :
    E (fun ω => wick k (fun i => f i ω) B) = (moment E f * expo (-k)) B := mean_power h _ B

/-- The mean in another state is the exponential of the difference of the cumulants. -/
theorem mean_change {E E' : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E' f)
    (h1 : E' (fun _ => 1) = 1) (B : Finset J) :
    E' (fun ω => wick (cumul E f) (fun i => f i ω) B) = expo (cumul E' f - cumul E f) B := by
  rw [mean_wick h, ← expo_cumulant h1, ← expo_add, sub_eq_add_neg]

theorem mean_zero {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f)
    (h1 : E (fun _ => 1) = 1) {B : Finset J} (hB : B.Nonempty) :
    E (fun ω => wick (cumul E f) (fun i => f i ω) B) = 0 := by
  rw [mean_change h h1, sub_self, expo_zero, Series.one_apply, ite_eq_right hB.ne_empty]

/-- The mean of a product of corrected products, with any linear functional outside. -/
theorem mean_groups [Fintype L] {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f)
    (g : J → L) (k : Series J ℝ) (B : Finset J) :
    E (fun ω => ∏ l, wick k (fun i => f i ω) (B.filter fun i => g i = l)) =
      ∑ S ∈ B.powerset, E (fun ω => wick k (fun i => f i ω) S) * expo (cross g k) (B \ S) := by
  have e (ω : Ω) : ∏ l, wick k (fun i => f i ω) (B.filter fun i => g i = l) =
      (power (fun i => f i ω) * (expo (-k) * expo (cross g k))) B := by
    rw [← mul_assoc]; exact prod_wick g k _ B
  simp only [e]
  rw [mean_power h, ← mul_assoc]
  refine (Series.mul_apply _ _ _).trans (sum_congr rfl fun S _ => ?_)
  rw [mean_wick h]

/-- In the mean of a product of Appell products every block meets two factors. -/
theorem mean_cross [Fintype L] {E : (Ω → ℝ) → ℝ} {f : J → Ω → ℝ} (h : Linear E f)
    (h1 : E (fun _ => 1) = 1) (g : J → L) (B : Finset J) :
    E (fun ω => ∏ l, wick (cumul E f) (fun i => f i ω) (B.filter fun i => g i = l)) =
      expo (cross g (cumul E f)) B := by
  rw [mean_groups h, sum_eq_single_of_mem ∅ (empty_mem_powerset B), sdiff_empty, mean_change h h1,
    expo_empty, one_mul]
  intro S _ hS
  rw [mean_zero h h1 (Finset.ne_empty_iff_nonempty.1 hS), zero_mul]

/-- The product of two tables of the same kind. -/
theorem wick_mul (k : Series J ℝ) (t : J → ℝ) (g : J → Bool) (B : Finset J) :
    wick k t (B.filter fun i => g i = true) * wick k t (B.filter fun i => g i = false) =
      ∑ S ∈ B.powerset, wick k t S * expo (cross g k) (B \ S) := by
  rw [← Series.mul_apply, ← prod_wick, groups, Fintype.prod_bool]

variable [Fintype J]

/-- The Appell table has mean zero. -/
theorem mean_appell [Nonempty J] {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {x : J → V}
    (h : Linear E fun i => Q (x i)) (h1 : E (fun _ => 1) = 1) : E (appell E Q x) = 0 := by
  rw [← mean_zero h h1 univ_nonempty]
  exact congrArg E (funext fun ω => corrected_eq _ _ ω)

/-- The Appell table of one state in the mean of another one. -/
theorem mean_appell_change {E E' : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {x : J → V}
    (h : Linear E' fun i => Q (x i)) (h1 : E' (fun _ => 1) = 1) :
    E' (appell E Q x) =
      expo (cumul E' (fun i => Q (x i)) - cumul E fun i => Q (x i)) univ := by
  rw [← mean_change h h1]
  exact congrArg E' (funext fun ω => corrected_eq _ _ ω)

/-- The table corrected to the third order in its own mean. -/
theorem mean_third {E : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {x : J → V}
    (h : Linear E fun i => Q (x i)) (h1 : E (fun _ => 1) = 1) :
    E (third E Q x) = expo (cut (fun A => ¬ #A ≤ 3) (cumul E fun i => Q (x i))) univ := by
  have e (ω : Ω) : third E Q x ω = wick (low (cumul E fun i => Q (x i))) (fun i => Q (x i) ω) univ :=
    corrected_eq _ _ ω
  rw [show third E Q x = _ from funext e, mean_wick h, ← expo_cumulant h1, ← expo_add]
  refine congrArg (fun F : Series J ℝ => expo F univ) ?_
  ext A
  by_cases k : #A ≤ 3 <;> simp [low, cut, k]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end

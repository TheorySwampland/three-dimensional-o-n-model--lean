module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Offset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Differences with one chosen even offset per slot. A slot is removed from
the alternating sum when the two readings are joined, slow/fine.md (6)–(7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι κ : Type} {H : Finset ι} {i : ι}

/-- The mixed difference over the slots whose offsets are still present. -/
def alt (H : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ U ∈ H.powerset, (-1:ℝ) ^ (#H - #U) * f U

theorem alt_empty (f : Finset ι → ℝ) : alt ∅ f = f ∅ := by simp [alt]

theorem alt_congr {f g : Finset ι → ℝ} (h : ∀ U ⊆ H, f U = g U) : alt H f = alt H g :=
  sum_congr rfl fun U hU => congrArg _ (h U (mem_powerset.mp hU))

theorem alt_sub (H : Finset ι) (f g : Finset ι → ℝ) :
    alt H (fun U => f U - g U) = alt H f - alt H g := by
  simp only [alt, mul_sub, sum_sub_distrib]

theorem alt_sum (H : Finset ι) (S : Finset κ) (f : Finset ι → κ → ℝ) :
    alt H (fun U => ∑ a ∈ S, f U a) = ∑ a ∈ S, alt H fun U => f U a := by
  simp only [alt, mul_sum]
  exact sum_comm

theorem abs_alt_le {f : Finset ι → ℝ} {B : ℝ} (h : ∀ U ⊆ H, |f U| ≤ B) :
    |alt H f| ≤ 2 ^ #H * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _U ∈ H.powerset, B := sum_le_sum fun U hU => by
          simpa using h U (mem_powerset.mp hU)
    _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; rfl

variable [DecidableEq ι]

theorem alt_insert (hi : i ∉ H) (f : Finset ι → ℝ) :
    alt (insert i H) f = alt H fun U => f (insert i U) - f U := by
  unfold alt
  rw [sum_powerset_insert hi, ← sum_add_distrib, card_insert_of_notMem hi]
  refine sum_congr rfl fun U hU => ?_
  have h := mem_powerset.mp hU
  rw [card_insert_of_notMem (notMem_mono h hi), Nat.add_sub_add_right,
    Nat.succ_sub (card_le_card h), pow_succ]
  ring

theorem alt_erase (hi : i ∈ H) (f : Finset ι → ℝ) :
    alt H f = alt (H.erase i) fun U => f (insert i U) - f U := by
  simpa only [insert_erase hi] using alt_insert (H := H.erase i) (notMem_erase i H) f

/-- The point list with the offsets of the chosen slots. -/
def shifted (x z : ι → Site) (U : Finset ι) (i : ι) : Site :=
  if i ∈ U then x i + z i else x i

theorem shifted_empty (x z : ι → Site) : shifted x z ∅ = x := by
  funext i; simp [shifted]

theorem shifted_insert (x z : ι → Site) (U : Finset ι) (i : ι) :
    shifted x z (insert i U) = Function.update (shifted x z U) i (x i + z i) := by
  funext a
  by_cases h : a = i
  · subst a; simp [shifted]
  · simp [shifted, h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end

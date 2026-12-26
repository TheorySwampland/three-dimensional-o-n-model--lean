module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Cube

/-! Multipliers bounded on the natural families, with a common cost at the fixed
marks. Composition is the product of multipliers in the finite-slot series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair

open Finset Table.Partition Table.Partition.Series Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)

open scoped Classical

variable {V : Type} {P : Form V → ℝ → Prop} {D F G : Form V} {J : ℕ} {u x y : ℝ}

/-- An operator estimate for left multiplication. -/
structure Acts (P : Form V → ℝ → Prop) (M : Form V) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  natural : Natural M
  apply : ∀ {G c}, Natural G → P G c → 0 ≤ c → P (M * G) (x*c)

namespace Price

variable (h : Price P D J u)

include h

theorem zero_acts : Acts P 0 0 := by
  refine ⟨le_rfl,natural_zero,fun _ _ _ => ?_⟩
  rw [zero_mul,zero_mul]
  exact h.zero

theorem grow (hF : Acts P F x) (hle : x ≤ y) : Acts P F y :=
  ⟨hF.nonneg.trans hle,hF.natural,fun hG h' hc =>
    h.mono (hF.apply hG h' hc) (mul_le_mul_of_nonneg_right hle hc)⟩

theorem plus (hF : Acts P F x) (hG : Acts P G y) : Acts P (F+G) (x+y) := by
  refine ⟨add_nonneg hF.nonneg hG.nonneg,hF.natural.add hG.natural,fun {H c} hH h' hc => ?_⟩
  rw [add_mul,add_mul]
  exact h.add (hF.apply hH h' hc) (hG.apply hH h' hc)

theorem minus (hF : Acts P F x) (hG : Acts P G y) : Acts P (F-G) (x+y) := by
  refine ⟨add_nonneg hF.nonneg hG.nonneg,hF.natural.sub hG.natural,fun {H c} hH h' hc => ?_⟩
  rw [sub_mul,add_mul]
  exact h.sub (hF.apply hH h' hc) (hG.apply hH h' hc)

omit h in
theorem times (hF : Acts P F x) (hG : Acts P G y) : Acts P (F*G) (x*y) := by
  refine ⟨mul_nonneg hF.nonneg hG.nonneg,hF.natural.mul hG.natural,fun {H c} hH h' hc => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact hF.apply (hG.natural.mul hH) (hG.apply hH h' hc) (mul_nonneg hG.nonneg hc)

theorem scaled (t : ℝ) (hF : Acts P F x) : Acts P (scalar t * F) (|t| * x) := by
  refine ⟨mul_nonneg (abs_nonneg _) hF.nonneg,(natural_scalar t).mul hF.natural,
    fun {H c} hH h' hc => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact h.scale _ (hF.apply hH h' hc)

omit h in
theorem power (hF : Acts P F x) (n : ℕ) : Acts P (F^n) (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    refine ⟨zero_le_one,?_,fun {H c} _ h' _ => ?_⟩
    · have h₁ : scalar (V := V) 1 = 1 := by funext a b; exact map_one _
      rw [← h₁]
      exact natural_scalar _
    · rw [one_mul,one_mul]; exact h'
  | succ n ih => rw [pow_succ,pow_succ]; exact times ih hF

theorem sum {ι : Type} (s : Finset ι) {f : ι → Form V} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Acts P (f i) (c i)) : Acts P (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact h.zero_acts
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact h.plus (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem piece_acts (hD : Natural D) (hu : 0 ≤ u) (s : Bool) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    Acts P (piece s d D) u :=
  ⟨hu,hD.piece _ _,fun hF h' _ => h.insert s d hd hF h'⟩

end Price

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair
end

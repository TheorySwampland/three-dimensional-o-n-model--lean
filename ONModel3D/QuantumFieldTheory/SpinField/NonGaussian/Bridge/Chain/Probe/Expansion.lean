module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Move
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Subset
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Power

/-! Expand each probe into the used part of its time and a double harmonic in the residual graph. The starting and final radii may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

theorem positive (g : Graph I E) (Q : I → ℝ) (l : List I) :
    Nonneg Q (table g Q l) := by
  intro p n r hr hu
  induction l generalizing p n with
  | nil => exact Sector.tagged_nonneg g r p n
  | cons x l ih =>
    rw [table_cons g Q hr]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hu x)) (ih ..))
      (div_nonneg (add_nonneg (ih ..) (ih ..)) zero_le_two)

theorem expansion (g : Graph I E) (Q w : I → ℝ) (k : ℕ) (Y : J → I)
    {l : List J} (hl : l.Nodup) (hq : 0 ≤ q) (p n : I → ℕ) :
    ((tap w)^[k] (table g Q (l.map Y))) p n q =
      expand Y l.toFinset Q q (fun p n => ((tap w)^[k] (base g)) p n q) p n := by
  induction l generalizing p n with
  | nil => simp [expand,signs,spendOn,doubled,table]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,List.map_cons,move g Q w hq,
      expand_insert Y (by simpa using hj),ih hl,ih hl,ih hl]

omit [Fintype I] in
theorem expand_start (Y : J → I) (S : Finset J) (Q : I → ℝ)
    (L : (I → ℕ) → (I → ℕ) → ℝ) (p n : I → ℕ) :
    expand Y S Q Q L p n = signs Y S L p n := by
  rw [expand,Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp [spendOn]
  · intro U _ hu
    obtain ⟨j,hj⟩ := Finset.ne_empty_iff_nonempty.mp hu
    exact mul_eq_zero_of_left (Finset.prod_eq_zero hj (sub_self _)) _

def mixed (g : Graph I E) (w : I → ℝ) (k : ℕ) (Y : J → I) (S : Finset J) (q : I → ℝ) :=
  signs Y S (fun p n => ((tap w)^[2*k] (base g)) p n q / vacuum g q / pairing k) 0 0

def harmonic (g : Graph I E) (Y : J → I) (S : Finset J) (q : I → ℝ) :=
  signs Y S (Sector.residual g q) 0 0

def terminal (g : Graph I E) (Y : J → I) (S : Finset J) (Q q : I → ℝ) :=
  ∑ U ∈ S.powerset, spendOn Y U Q q * harmonic g Y (S \ U) q

omit [Fintype I] in
theorem signs_div (Y : J → I) (S : Finset J) (c : ℝ)
    (L : (I → ℕ) → (I → ℕ) → ℝ) (p n : I → ℕ) :
    signs Y S (fun u v => L u v / c) p n = signs Y S L p n / c := by
  rw [signs,signs,← Finset.sum_div,div_right_comm]

theorem mixed_eq (g : Graph I E) (w : I → ℝ) (k : ℕ) (Y : J → I) (S : Finset J)
    (hq : 0 ≤ q) :
    mixed g w k Y S q =
      ((tap w)^[2*k] (table g q (S.toList.map Y))) 0 0 q / vacuum g q / pairing k := by
  rw [expansion g q w _ _ (Finset.nodup_toList _) hq,Finset.toList_toFinset,expand_start,
    mixed,signs_div,signs_div]

theorem terminal_eq (g : Graph I E) (Y : J → I) (S : Finset J) (Q : I → ℝ) (hq : 0 ≤ q) :
    terminal g Y S Q q = table g Q (S.toList.map Y) 0 0 q / vacuum g q := by
  have hh := expansion g Q 0 0 Y (Finset.nodup_toList S) hq 0 0
  simp only [Finset.toList_toFinset,Function.iterate_zero_apply] at hh
  rw [terminal,hh,expand,Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [mul_div_assoc,← signs_div]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Positivity

/-! Quantize the finite forecast once. Every intermediate field
containing the resulting label permits the same uniform estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Filter

variable {Ω B I : Type*} {L X : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] [Fintype I]
    {b : Ω → B} {F : I → Ω → ℝ} {W : B → I → Ω → ℝ}

def code (n : ℕ) (x : ℝ) : Fin (n+1) :=
  ⟨⌊(n:ℝ)*clip x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    ((mul_le_mul_of_nonneg_left (clip_le_one x) (Nat.cast_nonneg n)).trans_eq (mul_one _)))⟩

theorem measurable_code (n : ℕ) : Measurable (code n) := by
  refine measurable_to_countable' (f := code n) ?_
  intro k
  have he : code n ⁻¹' {k} =
      (fun x => ⌊(n:ℝ)*clip x⌋₊) ⁻¹' {(k:ℕ)} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    exact Fin.val_inj.symm
  rw [he]
  exact ((measurable_const.mul measurable_clip).nat_floor) (measurableSet_singleton _)

def decode (n : ℕ) (k : Fin (n+1)) : ℝ := (k.val:ℝ)/n

theorem decode_unit (n : ℕ) (k : Fin (n+1)) : 0 ≤ decode n k ∧ decode n k ≤ 1 := by
  unfold decode
  constructor
  · positivity
  · by_cases h : n = 0
    · simp [h]
    rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact_mod_cast Nat.le_of_lt_succ k.isLt

theorem code_error {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    |x - decode n (code n x)| ≤ 1/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change |x - (⌊(n:ℝ)*clip x⌋₊:ℝ)/n| ≤ 1/(n:ℝ)
  rw [clip_eq hx.1 hx.2]
  have hl := Nat.floor_le (mul_nonneg hn'.le hx.1)
  have hu := Nat.lt_floor_add_one ((n:ℝ)*x)
  have hz : (⌊(n:ℝ)*x⌋₊:ℝ)/(n:ℝ) ≤ x := by
    rw [div_le_iff₀ hn',mul_comm x]
    exact hl
  rw [abs_of_nonneg (sub_nonneg.mpr hz),sub_le_iff_le_add,← add_div,le_div_iff₀ hn',mul_comm x]
  linarith only [hu]

def labels (μ : Measure Ω) (X : MeasurableSpace Ω) (b : Ω → B) (n : ℕ)
    (ω : Ω) (k : B) : Fin (n+1) :=
  code n (forecast (m := m) μ X b k ω)

omit [IsProbabilityMeasure μ] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem labels_measurable (n : ℕ) : Measurable[X] (labels (m := m) μ X b n) := by
  let _ : MeasurableSpace Ω := X
  exact Measurable.of_eval fun k => (measurable_code n).comp
    (stronglyMeasurable_condExp (μ := μ) (f := mark b k) (m := X)).measurable

theorem refine_label (hX : X ≤ m) (hb : Measurable b) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {L : MeasurableSpace Ω}, L ≤ X →
      Measurable[L] (labels (m := m) μ X b n) →
      ∀ {I : Type*} [Fintype I] {F : I → Ω → ℝ} {W : B → I → Ω → ℝ},
        (∀ i, Measurable[X] (F i)) →
        (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
        (∀ k i, Measurable[L] (W k i)) →
        (∀ k i ω, 0 ≤ W k i ω) →
        (∀ k ω, ∑ i, W k i ω = 1) →
        |∫ ω, score (m := m) μ L F W (b ω) ω ∂μ| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((Fintype.card B:ℝ)/ε))
  have hnR : 0 < (n:ℝ) := (le_max_left ..).trans_lt hn
  have hn' : 0 < n := Nat.cast_pos.mp hnR
  refine ⟨n,fun {L} hLX hL {I} _ {F} {W} hFm hF hWm hW₀ hW₁ => ?_⟩
  let V (k : B) (ω : Ω) := decode n (labels (m := m) μ X b n ω k)
  have hVm (k : B) : Measurable[L] (V k) :=
    (measurable_of_countable (decode n)).comp ((measurable_pi_apply k).comp hL)
  have hV (k : B) (ω : Ω) : |V k ω| ≤ 1 :=
    (abs_of_nonneg (decode_unit n _).1).trans_le (decode_unit n _).2
  refine (cancellation (m := m) hW₀ hW₁ hLX hX hFm hF hWm hb hVm hV).trans ?_
  have hError (k : B) : (∫ ω, |forecast (m := m) μ X b k ω - V k ω| ∂μ) ≤ 1/(n:ℝ) := by
    have hu := condExp_unit (m := m) (μ := μ) hX (mark_measurable (m := m) hb k) (mark_unit b k)
    have hd : ∀ᵐ ω ∂μ, |forecast (m := m) μ X b k ω - V k ω| ≤ 1/(n:ℝ) :=
      hu.mono fun _ hω => code_error hn' hω
    exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) hd).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  calc
    _ ≤ ∑ _k : B, 1/(n:ℝ) := Finset.sum_le_sum fun k _ => hError k
    _ = (Fintype.card B:ℝ)/n := by simp [div_eq_mul_inv]
    _ ≤ ε := by
      rw [div_le_iff₀ hnR,mul_comm ε]
      exact ((div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hn)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end

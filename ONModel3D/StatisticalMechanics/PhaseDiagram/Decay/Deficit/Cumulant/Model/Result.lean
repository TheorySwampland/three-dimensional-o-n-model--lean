module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Edge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Start

/-! The merging theorem for the amplitudes, theorem A of
research/phase-diagram/work/deficit-merge.md with the sum of the errors of the layers. The bound
contains the largest cost of a reachable state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model

open Finset MeasureTheory
open QuantumFieldTheory.SpinField.Critical
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ι : Type} [Fintype ι] [DecidableEq ι] {P : Param} {i j : Fin N}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

omit [Fintype ι] in
theorem edge_zero {K : Frame ι} {D : Finset (Finset (Option ι))} {J t : ℕ} {s : State ι}
    (h : Reach K 0 J (initial D) t s) : s.edge 0 = 0 := by
  induction h with
  | start => rfl
  | step _ _ k ih => rw [Count.Step.edge k, record, Function.update_of_ne (Nat.succ_ne_zero _).symm, ih]
  | next _ _ _ ih => exact ih

theorem edge_total {K : Frame ι} {D : Finset (Finset (Option ι))} (hD : Family D) {J t : ℕ}
    {s : State ι} (h : Reach K 0 J (initial D) t s) :
    ∑ l ∈ range (J + 1), s.edge l ≤ Fintype.card ι := by
  obtain ⟨w, hw⟩ := (((range (J + 1)).image K.near).finite_toSet).bddAbove
  exact (Count.edge_le hD h (w := w) _ fun l hl => hw (mem_coe.2 (mem_image_of_mem _ hl))).trans
    (Nat.sub_le _ _)

omit [DecidableEq ι] in
/-- The product of the sizes of the labels after the layer `t`. -/
theorem size_prod (hP : P.Fits) (r : ι → ℕ) (t : ℕ) : ∏ k, P.size (r k) =
    P.β ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι) *
      (P.M:ℝ) ^ (P.ρ * ∑ k, ((t:ℝ) - r k)) := by
  have hM := hP.M_pos
  have hL := hP.L
  have h (k : ι) : P.size (r k) = P.β * ((P.L / P.M ^ t) ^ P.ρ * (P.M:ℝ) ^ (P.ρ * ((t:ℝ) - r k))) := by
    rw [Param.size, mul_comm P.ρ, Real.rpow_mul hM.le, ← Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_sub hM, Real.rpow_natCast, Real.rpow_natCast]
    congr 2
    field_simp
  rw [prod_congr rfl fun k _ => h k, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    card_univ, ← Real.rpow_natCast ((P.L / P.M ^ t) ^ P.ρ), ← Real.rpow_mul (by positivity),
    ← Real.rpow_sum_of_pos hM, mul_sum, mul_assoc]

/-- The weight of a reachable state is bounded by its cost. -/
theorem weight_le (hP : P.Fits) (hJ : (P.M:ℝ) ^ P.J ≤ P.L)
    (h : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure) (x : ι → Site) (E : Set Site)
    (Z : SpinConfiguration N → ℝ) {D : Finset (Finset (Option ι))} (hD : Family D) {t : ℕ}
    {s : State ι} (hs : Reach (frame P x E) 0 P.J (initial D) t s) {Z₀ : ℝ}
    (hZ : cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) : (tower P i j ν h x E Z).weight s ≤
      (16 * P.M * P.Λ ^ 2 * P.β) ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι) * Z₀ := by
  have hM := hP.M_pos
  have hM1 : (1:ℝ) ≤ P.M := by exact_mod_cast (by have := hP.three; omega : 1 ≤ P.M)
  have hL := hP.L
  have hΛ := hP.one
  have hβ := hP.β
  have h1 : (1:ℝ) ≤ 16 * P.M * P.Λ ^ 2 := by
    have := one_le_pow₀ hΛ (n := 2)
    nlinarith
  have hpay (l) (hl : l ∈ Icc 1 P.J) : (tower P i j ν h x E Z).pay l ^ s.edge l =
      (16 * P.M * P.Λ ^ 2) ^ s.edge l * (P.L / P.M ^ l) ^ (P.ε * s.edge l) := by
    have h2 : 1 ≤ P.L / P.M ^ l := by
      rw [one_le_div (by positivity)]
      exact (pow_le_pow_right₀ hM1 (mem_Icc.1 hl).2).trans hJ
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast, ← mul_pow]
    congr 1
    change 16 * (P.M * max 1 (P.L / P.M ^ l) ^ P.ε) * P.Λ ^ 2 = _
    rw [max_eq_right h2]; ring
  have e : ∏ l ∈ range (P.J + 1), (tower P i j ν h x E Z).pay l ^ s.edge l =
      (16 * P.M * P.Λ ^ 2) ^ (∑ l ∈ range (P.J + 1), s.edge l) *
        ∏ l ∈ Icc 1 P.J, (P.L / P.M ^ l) ^ (P.ε * s.edge l) := by
    have hr : range (P.J + 1) = insert 0 (Icc 1 P.J) := by ext l; simp; omega
    have h0 : 0 ∉ Icc 1 P.J := by simp
    rw [hr, prod_insert h0, sum_insert h0, edge_zero hs, pow_zero, one_mul, zero_add,
      prod_congr rfl hpay, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hc : 0 ≤ cost P.M P.L P.ρ P.ε P.J t s := by unfold cost; positivity
  change (∏ l ∈ range (P.J + 1), (tower P i j ν h x E Z).pay l ^ s.edge l) *
    ∏ k, P.size (s.time k) ≤ _
  rw [e, size_prod hP _ t]
  calc _ = (16 * P.M * P.Λ ^ 2) ^ (∑ l ∈ range (P.J + 1), s.edge l) *
        (P.β ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι)) *
          cost P.M P.L P.ρ P.ε P.J t s := by unfold cost; ring
    _ ≤ (16 * P.M * P.Λ ^ 2) ^ Fintype.card ι *
        (P.β ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι)) * Z₀ := by
        gcongr
        exact edge_total hD hs
    _ = _ := by rw [mul_pow _ P.β]; ring

/-- The relative error of the layer `l`. -/
def fault (P : Param) (l : ℕ) : ℝ :=
  2 * ((1 + P.Λ) * (4 * (2 * P.d : ℕ)) ^ (2 * P.d) *
    (Real.exp (-(⌊P.cut l / (6 * P.d)⌋₊ - 1 : ℕ) / 2) + √(P.gain l) * P.cut l ^ (2 * P.d)))

/-- Theorem A for the amplitudes, with the sums (P4) of the covariances. -/
theorem cumulant_merge (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hP : P.Fits) {β C : ℝ} (I : Input β i j ν C P)
    (h0 : ∀ x, link ν.toMeasure (amp i j x) (amp i j x) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ) ^ P.J ≤ P.L) (x : ι → Site) {E : Set Site} {Z : SpinConfiguration N → ℝ}
    (hZ : Tame Z) (hZ2 : ∫ σ, Z σ ^ 2 ∂ν.toMeasure ≤ 1) (hZE : Measurable[sites E] Z)
    {D : Finset (Finset (Option ι))} (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B)
    (hl : ∑ B ∈ D, #B ≤ P.d) {Z₀ : ℝ} (hW : ∀ t s, Reach (frame P x E) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    |∏ B ∈ D, cum ν.toMeasure (fun k => k.elim Z fun k => amp i j (x k)) B| ≤
      branch (initial D) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι * Z₀ *
          ((P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι) +
            ∑ t ∈ Ico 0 P.J, 2 * P.d * (fault P (t+1) * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι)))) := by
  have hmove : ∀ z, MeasurePreserving (move z) ν.toMeasure ν.toMeasure :=
    fun z => Ratio.Trace.Shift.stationary hr z
  let S := tower P i j ν hmove x E Z
  have hS : S.Good := tower_good hr hP I hmove x hZ hZ2 hZE
  have hA : 0 ≤ P.Λ ^ Fintype.card ι := pow_nonneg (zero_le_one.trans hP.one) _
  let W (t : ℕ) : ℝ :=
    (16 * P.M * P.Λ ^ 2 * P.β) ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι) * Z₀
  have hW' (t s) (k : Reach S.frame 0 S.last (initial D) t s) : S.weight s ≤ W t :=
    weight_le hP hJ hmove x E Z hD k (hW t s k)
  have hq : 0 ≤ S.unit ^ S.label := pow_nonneg (zero_le_one.trans hS.unit_one) _
  have h := Tower.merge_bound (a := fun _ : Unit => (1:ℝ)) hS hA (Nat.zero_le _)
    (start_valid I hP hs h0 hmove x E Z hD hc hl)
    (fun _ _ _ f g _ _ _ => ⟨notMem_empty f, notMem_empty g⟩) hW'
    (T := S.unit ^ S.label * (P.Λ ^ Fintype.card ι * W P.J)) fun s D' k V => by
      refine (V.abs_value_le hS _).trans ?_
      simp only [Fintype.sum_unique, abs_one, one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW' _ _ k) hA) hq
  have e : value ν.toMeasure S.model.move S.extra (fun _ : Unit => (1:ℝ)) (initial D).blocks
      (startDress i j x) = ∏ B ∈ D, cum ν.toMeasure (fun k => k.elim Z fun k => amp i j (x k)) B := by
    simp only [value, Fintype.sum_unique, startDress, one_mul]
    refine prod_congr rfl fun B _ => congrArg (fun G => cum ν.toMeasure G B) (funext fun k => ?_)
    cases k with
    | none => rfl
    | some k => exact avg_single S.model _
  rw [e] at h
  refine h.trans_eq (congrArg _ ?_)
  have hf (t : ℕ) : 2 * (S.label:ℝ) * S.error (fun _ : Unit => (1:ℝ)) (P.Λ ^ Fintype.card ι) (t+1)
      (W t) = S.unit ^ S.label * (P.Λ ^ Fintype.card ι * (16 * P.M * P.Λ ^ 2 * P.β) ^ Fintype.card ι) *
        Z₀ * (2 * P.d * (fault P (t+1) * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι))) := by
    have hd : S.drift (t+1) = fault P (t+1) := rfl
    simp only [Tower.error, Fintype.sum_unique, abs_one, one_mul, hd, W]
    change 2 * (P.d:ℝ) * _ = _
    ring
  rw [sum_congr rfl fun t _ => hf t, ← mul_sum]
  have hu : S.unit = (P.d:ℝ) ^ 2 * (2 * P.d : ℕ) := rfl
  have hp : P.Λ ^ Fintype.card ι * (16 * P.M * P.Λ ^ 2 * P.β) ^ Fintype.card ι =
      (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι := by rw [← mul_pow]; congr 1; ring
  have hlast : S.last = P.J := rfl
  rw [← hp, ← hu, hlast]
  change S.unit ^ P.d * (P.Λ ^ Fintype.card ι * W P.J) + _ = _
  simp only [W]
  change _ + S.unit ^ P.d * _ * _ * _ = _
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model
end

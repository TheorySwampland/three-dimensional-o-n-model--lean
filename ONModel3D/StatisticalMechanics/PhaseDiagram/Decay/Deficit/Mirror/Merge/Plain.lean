module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Value

/-! The unweighted merge, with the history charged at auxiliary positions. The sum of all
layer errors is absorbed by the existing fault bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Tower Family initial State cost Reach Dress Close value branch)
open Cumulant.Model (Param Input startDress fault)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable [Fintype ι] {P : Param} {L : ι → List (Finset ι)}
  {a b : Fin N} {β C : ℝ} {D : Finset (Finset (Option ι))} {y : ι → Site}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure} {Z₀ : ℝ}

/-- On the terminal level the crude absolute moment estimate suffices for unmarked labels. -/
theorem plain_last (hy : Aligned P x y L) (hP : P.Fits) (hJ : (P.M:ℝ)^P.J ≤ P.L)
    (hS : (grouped P a b ν hm x L).Good) (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    {s : State ι} {d : Dress ι (SpinConfiguration N) Unit} (hr : Reach (frame P x L) 0 P.J (initial D) P.J s)
    (hz : cost P.M P.L P.ρ P.ε P.J P.J s ≤ Z₀)
    (hv : (grouped P a b ν hm x L).Valid ∅ (fun _ j => amp a b (x j))
      (P.Λ ^ Fintype.card ι) P.J 0 0 s d) :
    |value ν.toMeasure Cumulant.Model.move (fun _ => 0) (fun _ => 1) s.blocks d| ≤
      scale P (Fintype.card ι) Z₀ * width P (Fintype.card ι) P.J := by
  let S := grouped P a b ν hm x L
  have hw : S.weight s ≤ weightCap P (Fintype.card ι) Z₀ P.J := hy.weight hP hJ hD hn hr hz
  have ha := pow_nonneg (zero_le_one.trans hP.one) (Fintype.card ι)
  have hq : 0 ≤ S.unit ^ S.label := pow_nonneg (zero_le_one.trans hS.unit_one) _
  have h := hv.abs_value_le hS (fun _ => (1:ℝ))
  simp only [Fintype.sum_unique, abs_one, one_mul] at h
  rw [← price_eq]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw ha) hq)

theorem plain (h : Groups P x L) (hy : Aligned P x y L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hP : P.Fits) (hsmall : P.Small) (I : Input β a b ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp a b v) (amp a b v) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ)^P.J ≤ P.L) (hb : (1 + 4 * (P.K:ℝ))^3 * mass P.K ≤ 1 + P.Λ)
    (hD : Family D) (hn : ∀ B ∈ D, none ∉ B) (hc : ∀ j, ∃ B ∈ D, some j ∈ B)
    (hl : ∑ B ∈ D, #B ≤ P.d)
    (hW : ∀ t s, Reach (Cumulant.Model.frame P y ∅) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    |∏ B ∈ D, Cumulant.cum ν.toMeasure (fun k => k.elim (fun _ => 0) fun k => amp a b (x k)) B| ≤
      2 * branch (initial D) *
        (scale P (Fintype.card ι) Z₀ * width P (Fintype.card ι) P.J) := by
  have hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure :=
    fun z => Ratio.Trace.Shift.stationary hr z
  have hd : Fintype.card ι ≤ P.d := by
    have hu : univ.map .some ⊆ D.biUnion id := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_map.1 hj
      obtain ⟨B,hB,hk⟩ := hc k
      exact mem_biUnion.2 ⟨B,hB,hk⟩
    simpa using (card_le_card hu).trans (card_biUnion_le.trans hl)
  have hS := h.good (hm := hm) hr hP I hd hb
  have hv := start (hm := hm) (x := x) (L := L) I hP hs h₀ hD hc hl
  have h₁ := signed_merge hy hP hJ hS hD hn hW (fun _ : Unit => (1:ℝ)) hv
    (fun _ _ _ i j _ _ _ => ⟨notMem_empty i,notMem_empty j⟩)
    (fun _ _ he => plain_last hy hP hJ hS hD hn he (hW _ _ (hy.history hn he)))
  have he : value ν.toMeasure Cumulant.Model.move (fun _ => 0) (fun _ : Unit => (1:ℝ))
      D (startDress a b x) = ∏ B ∈ D, Cumulant.cum ν.toMeasure
        (fun k => k.elim (fun _ => 0) fun k => amp a b (x k)) B := by
    simp only [value, Fintype.sum_unique, startDress, one_mul]
    refine prod_congr rfl fun B _ => congrArg (fun G => Cumulant.cum ν.toMeasure G B)
      (funext fun k => ?_)
    cases k with
    | none => rfl
    | some k => exact Cumulant.avg_single (Cumulant.Model.calculus a b ν hm) _
  rw [he] at h₁
  simp only [Fintype.sum_unique, abs_one, one_mul] at h₁
  have herr : errors P (Fintype.card ι) ≤ width P (Fintype.card ι) P.J :=
    (Cumulant.Model.fault_sum hP hsmall hJ hd).trans (Real.one_le_rpow
      ((one_le_div (by have := hP.M_pos; positivity)).2 hJ)
      (mul_nonneg hP.ρ (Nat.cast_nonneg _)))
  have hz := (show 0 ≤ cost P.M P.L P.ρ P.ε P.J 0 (initial D) by
    have := hP.L; unfold cost; positivity).trans (hW 0 _ .start)
  have hp : 0 ≤ scale P (Fintype.card ι) Z₀ := by
    have := hP.β
    have := hP.one
    unfold scale
    positivity
  exact h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left herr hp)) (Nat.cast_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end

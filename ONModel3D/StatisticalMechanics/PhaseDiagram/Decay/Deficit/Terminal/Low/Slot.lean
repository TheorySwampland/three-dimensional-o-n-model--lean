module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

/-! Slotwise admissibility agrees with the masks on every suborder, including
the empty one. This makes the moment estimate directly applicable to Cap.low. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition Report Deficit.Subspace

variable {D : Finset Site} {A u s w C : ℝ} {R r K l b n : ℕ} {p t : ℤ}
    {B : Finset (Fin r)} {e : Fin r}

/-- Sites allowed at one slot of the original table. -/
def actual (D : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ)
    (e : Fin r) (t : ℤ) (u : ℝ) (a : Fin r) : Finset Site :=
  (ahead D A R r p).filter fun x => a = e → x 0 ∈ levels t u R

theorem actual_sub (a : Fin r) : actual D A R r p e t u a ⊆ ahead D A R r p :=
  filter_subset _ _

theorem actual_mark (x : Site) (hx : x ∈ actual D A R r p e t u e) :
    x 0 ∈ levels t u R := (mem_filter.mp hx).2 rfl

theorem mem_actual (a : Fin r) (x : ↥D) :
    x.val ∈ actual D A R r p e t u a ↔ Cap.slots A R p e (band D t u R) a x := by
  simp only [actual,ahead,mem_filter,x.property,true_and,Cap.slots,level_iff,band,
    Set.mem_ofPred_eq,and_assoc]

theorem mask_actual (x : ↥B → ↥D) :
    Cap.mask (Cap.slots A R p e (band D t u R)) B x =
      if ∀ a : ↥B, (x a).val ∈ actual D A R r p e t u a.val then 1 else 0 := by
  classical
  simp only [Cap.mask,mem_actual]

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
    {P : Protocol ↥D K} {G ζ : Record K → SpinConfiguration N → ℝ} {ξ : Record K}

theorem low_rect :
    Tensor.square (Cap.low P (signal i j D) ν.toMeasure G (scaled i j ν R D)
      (Cap.slots A R p e (band D t u R)) B l ξ) =
      rect (fun a : ↥B => actual D A R r p e t u a.val)
        (fun x => passing P (signal i j D) ν.toMeasure l ξ G
          (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x)) := by
  rw [square_eq,← clip_size (D := D) (S := fun a : ↥B => actual D A R r p e t u a.val)
    (fun a => (actual_sub a.val).trans (filter_subset _ _))]
  refine congrArg size (funext fun x => ?_)
  rw [Cap.low,mask_actual,clip]
  split_ifs
  · rw [one_mul]; rfl
  · rw [zero_mul]

theorem low_empty (hq : Regular (signal i j D) ν.toMeasure) (hg : Weight G) (hB : B = ∅) :
    Tensor.square (Cap.low P (signal i j D) ν.toMeasure G (scaled i j ν R D)
      (Cap.slots A R p e (band D t u R)) B l ξ) ≤ 1 := by
  subst B
  let : IsEmpty ↥(∅ : Finset (Fin r)) := ⟨fun a => notMem_empty _ a.property⟩
  rw [low_rect,rect_size]
  have hg₁ := P.cond_le (k := l) (ξ := ξ) hq
    (fun η => (hg.tame_test η).integrable) hg.le_one
  have hg₀ := P.cond_nonneg (k := l) (ξ := ξ) hq hg.nonneg
  simpa [size,appell_eq,removed_empty,passing,abs_of_nonneg hg₀] using hg₁


theorem low_slot {P : Protocol ↥(slab s w R) K}
    (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hh : Region s w A R r p)
    (hz : Prior i j ν A C R r) (hs : Screened P (signal i j _) (past N p) b ζ)
    (hl : l ≤ b) (hn : 1 ≤ n) (hG : Weight G) (h₃ : #B ≤ 3)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (e : Fin r) (t : ℤ) :
    Tensor.square (Cap.low P (signal i j _) ν.toMeasure G (scaled i j ν R (slab s w R))
      (Cap.slots A R p e (band _ t u R)) B l ξ) ^ 2 ≤
      (r:ℝ)^(12*C+7)*budget P i j ν A R r n p l ξ*Cap.factor e (u^(1/4:ℝ)) B := by
  have hq := hs.signal.regular ν.toMeasure
  let X (a : ↥B) := actual (slab s w R) A R r p e t u a.val
  have hx (a : ↥B) : X a ⊆ ahead (slab s w R) A R r p := actual_sub _
  have h₃' : Fintype.card ↥B ≤ 3 := by simpa using h₃
  rw [Cap.factor]
  by_cases he : e ∈ B
  · rw [ite_eq_left he,low_rect]
    exact low_point h hY hh hz hs hl hn hG h₃' hx hu hu' ⟨e,he⟩ actual_mark
  rw [ite_eq_right he]
  rcases B.eq_empty_or_nonempty with hB | ⟨a,ha⟩
  · refine (pow_le_one₀ (Real.sqrt_nonneg _) (low_empty hq hG hB)).trans ?_
    rw [mul_one]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hh.order' (by linarith [hz.positive])) (budget_one hq)
  · rw [low_rect]
    have h₁ := low_point (ξ := ξ) h hY hh hz hs hl hn hG h₃' hx (hu.trans hu') le_rfl
      (t := 0) ⟨a,ha⟩ (fun _ hx' => all_levels (mem_filter.mp (hx _ hx')).1)
    rw [Real.one_rpow] at h₁
    exact h₁


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

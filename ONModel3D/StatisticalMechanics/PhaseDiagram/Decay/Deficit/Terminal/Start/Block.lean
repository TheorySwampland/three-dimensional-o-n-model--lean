module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start.Group

/-! A partition of the initial Gram matrix by the plane assigned to each minimum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset MeasureTheory Ladder.Walk Schatten

open scoped Classical

variable {N : ℕ+} {S : Finset Site} {r R L : ℕ} {A u : ℝ} {t : ℤ}
    {e : Fin r} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {Q : ↥S → SpinConfiguration N → ℝ} {E : (SpinConfiguration N → ℝ) → ℝ}
    {z : ↥(planes S A R r) → SpinConfiguration N → ℝ}

/-- The original table on one mirror block satisfies the static estimate
with the intersection of all tests as the weight. -/
theorem mirror (hQ : ∀ y, Tame ν.toMeasure (Q y)) (hz : ∀ p, Event (z p))
    (l : Positions e (band S t u R) → ↥(planes S A R r))
    (hl : ∀ x, Group A R (l x).val x.val) (p : ↥(planes S A R r))
    (hp : Opening A L R r p.val Q E (fun F => ∫ σ, z p σ * F σ ∂ν.toMeasure))
    (hu : 1/R ≤ u) (hu' : u ≤ 1) :
    Schatten.norm 4 (rowPart l p (columnPart l p
      (Cap.moment ν.toMeasure (joint z) (table A L R Q E e (band S t u R))))) ^ (1/2 : ℝ) ≤
        (r:ℝ) ^ (0.37 * (r:ℝ)) * u ^ (1/16 : ℝ) := by
  let f (x : Positions e (band S t u R)) :=
    if l x = p then Real.sqrt (shape A L R x.val) / Cap.height A L R r p.val (Cap.lift x.val)
    else 0
  have hg (x) (hx : l x = p) : Group A R p.val x.val := by rw [← hx]; exact hl x
  have hf (x) : |f x| ≤ 1 := by
    unfold f
    split
    · exact entry_le L (x := x) (hg x ‹_›)
    · norm_num
  let G := Cap.table A L R p.val Q E (Cap.slots A R p.val e (band S t u R)) univ
  have hh (x) (σ) : (if l x = p then table A L R Q E e (band S t u R) x else 0) σ =
      f x * G (Cap.lift x.val) σ := by
    by_cases hx : l x = p
    · simp only [f, ite_eq_left hx]
      exact entry L Q E (x := x) (hg x hx) σ
    · simp [f, hx]
  have ht := block_le (joint_event hz) (hz p) (joint_le hz p)
    (table_tame (A := A) (L := L) (R := R) (E := E) hQ) l p lift_injective hf hh
  exact (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) ht
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (hp e t u hu hu')

/-- Partition the positions by a choice of the initial mirror. This also
covers the empty position type. -/
theorem all_mirrors {s w : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hr : 1 ≤ r)
    {Q : ↥(slab s w R) → SpinConfiguration N → ℝ}
    {z : ↥(planes (slab s w R) A R r) → SpinConfiguration N → ℝ}
    (hQ : ∀ y, Tame ν.toMeasure (Q y)) (hz : ∀ p, Event (z p))
    (hp : ∀ p : ↥(planes (slab s w R) A R r), Opening A L R r p.val Q E
      (fun F => ∫ σ, z p σ * F σ ∂ν.toMeasure))
    (e : Fin r) (t : ℤ) (u : ℝ) (hu : 1/R ≤ u) (hu' : u ≤ 1) :
    Schatten.norm 4 (Cap.moment ν.toMeasure (joint z)
      (table A L R Q E e (band (slab s w R) t u R))) ^ (1/2 : ℝ) ≤
      (#(planes (slab s w R) A R r):ℝ) * ((r:ℝ)^(0.37 * (r:ℝ)) * u^(1/16:ℝ)) := by
  have he (x : Positions e (band (slab s w R) t u R)) :
      ∃ p : ↥(planes (slab s w R) A R r), Group A R p.val x.val := by
    obtain ⟨p, hm, hg, _⟩ := groups hA hR hr x.val
    exact ⟨⟨p,hm⟩, hg⟩
  choose l hl using he
  have h := joint_event hz
  refine (norm_le_sum_part (by norm_num) (Cap.moment_pos h.int h.nonneg
    (table_tame hQ)) l).trans ?_
  refine (sum_le_sum fun p _ => mirror hQ hz l hl p (hp p) hu hu').trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end

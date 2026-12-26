module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Fiber

/-! Summing over the connected endpoint partitions after taking the signed average within each term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test

open Finset

open MeasureTheory
open Resample (Chart)
open Box (ends shifted)
open Mirror.Insert (Rule)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Table.Partition (Within)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α] {Q : Chart Λ α}
  {e : Λ ↪ Tag f n} {H : Finset (Endpoint f n)} {l d J : ℕ} {C Y X : ℝ}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable [Zero α] {u : Tag f n → Mark} {Z : Finset (Tag f n → Mark)}

def Paid (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (l W : ℕ) (C Y : ℝ) (r : Fin n → Fin B) (D : Finset (Tag f n))
    (Q : Chart Λ α) (e : Λ ↪ Tag f n) (X : ℝ) (Z : Finset (Tag f n → Mark)) : Prop :=
  ∀ π : Finpartition (ends D), (∀ P ∈ π.parts, ¬ Within group P) →
    ∑ z ∈ Z, |run Q e z (fun y => Block.term i j ν π (place A.p (A.w ∘ r) y))| ≤
      X * (Box.rate l W C Y ^ #D * Mixed.volume W ^ #(D ∩ shifted f n))

omit [Zero α] [DecidableEq α] in
theorem part_of_paid (hx : 0 ≤ X)
    (hp : Paid A i j ν l W C Y r D Q e X Z)
    (π : Finpartition (ends D)) :
    ∑ z ∈ Z, |run Q e z (fun y => ∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) y) P)| ≤
      X * ((Box.rate l W C Y / unit i j ν R)^#D * Mixed.volume W ^ #(D ∩ shifted f n)) := by
  have hv := Box.volume_nonneg W
  have hrate := Box.rate_nonneg l W C Y
  have hy := Box.unit_nonneg i j ν R
  by_cases hc : ∀ P ∈ π.parts, ¬ Within group P
  · have ht := hp π hc
    have hb (z) :
        run Q e z (fun y => ∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) y) P) =
          run Q e z (fun y => Block.term i j ν π (place A.p (A.w ∘ r) y)) / unit i j ν R ^ #D := by
      simp only [run,Box.scale hc,← mul_div_assoc,← sum_div]
    simp only [hb,abs_div,abs_pow,abs_of_nonneg hy,← sum_div,div_pow,div_mul_eq_mul_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (by positivity)
  · simp only [run,Box.scale_zero hc,mul_zero,sum_const_zero,abs_zero]
    positivity

theorem part_sum (hf : Box.Fiber A K W r D u Z) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l)
    (hh : Front H) (hx : 0 ≤ X) (he : ∀ z ∈ Z, Nonempty (Offer A g W l d r D Q e H X z))
    (π : Finpartition (ends D)) :
    ∑ z ∈ Z, |run Q e z (fun y => ∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) y) P)| ≤
      X * ((Box.rate l W C Y / unit i j ν R)^#D * Mixed.volume W ^ #(D ∩ shifted f n)) :=
  part_of_paid hx (term_sum hf hr hI hS hj hn hd hd' hh hx he) π

omit [Zero α] [DecidableEq α] in
theorem linked_le (Q : Chart Λ α) (e : Λ ↪ Tag f n) (z : Tag f n → Mark) (D : Finset (Tag f n)) :
    |run Q e z (fun y => connected i j ν R A.p (A.w ∘ r) y D)| ≤
      ∑ π : Finpartition (ends D),
        |run Q e z (fun y => ∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) y) P)| := by
  simp only [run,connected,linked,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  by_cases h : Linked Prod.fst D π.parts
  · simp only [ite_eq_left h,le_refl]
  · simp only [ite_eq_right h,mul_zero,sum_const_zero,abs_zero,abs_nonneg]

def rate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R l W : ℕ) (C Y : ℝ) (m : ℕ) :=
  ((2*m:ℕ):ℝ)^2 * (Box.rate l W C Y / unit i j ν R)

theorem rate_nonneg (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R l W : ℕ) (C Y : ℝ) (m : ℕ) : 0 ≤ rate i j ν R l W C Y m :=
  mul_nonneg (sq_nonneg _) (div_nonneg (Box.rate_nonneg _ _ _ _) (Box.unit_nonneg _ _ _ _))

omit [Zero α] [DecidableEq α] in
theorem connected_of_paid (hx : 0 ≤ X)
    (hp : Paid A i j ν l W C Y r D Q e X Z) :
    ∑ z ∈ Z, |run Q e z (fun y => connected i j ν R A.p (A.w ∘ r) y D)| ≤
      (X * rate i j ν R l W C Y #D ^ #D) * Mixed.volume W ^ #(D ∩ shifted f n) := by
  have hv := Box.volume_nonneg W
  have hrate := Box.rate_nonneg l W C Y
  have hy := Box.unit_nonneg i j ν R
  refine (sum_le_sum fun z _ => linked_le Q e z D).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun π _ => part_of_paid hx hp π).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Table.Partition.card_partition_le (ends D))
    (by positivity)).trans_eq ?_
  rw [Box.card_ends, pow_mul, rate, mul_pow]
  ring

theorem connected_sum (hf : Box.Fiber A K W r D u Z) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l)
    (hh : Front H) (hx : 0 ≤ X) (he : ∀ z ∈ Z, Nonempty (Offer A g W l d r D Q e H X z)) :
    ∑ z ∈ Z, |run Q e z (fun y => connected i j ν R A.p (A.w ∘ r) y D)| ≤
      (X * rate i j ν R l W C Y #D ^ #D) * Mixed.volume W ^ #(D ∩ shifted f n) :=
  connected_of_paid hx (term_sum hf hr hI hS hj hn hd hd' hh hx he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test
end

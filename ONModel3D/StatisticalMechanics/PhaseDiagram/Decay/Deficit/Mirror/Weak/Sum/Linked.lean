module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Sum.Fiber
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Slice

/-! Only linked partitions enter the marked estimate on a fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

variable {B f n : ℕ} {A : Layout B f} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z u : Tag f n → Mark}
  {Z : Finset (Tag f n → Mark)} {a : ℕ}

theorem part_sum (hf : Box.Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hs : Size l (R/W)) (hI : Block.Input i j ν (l^4) W g C Y) (hm : Marked i j ν l W R g Y)
    (hd : 2 * #D ≤ l) (π : Finpartition (ends D))
    (hp : ∀ z ∈ Z, Spread R W (place A.p (A.w ∘ r) z) π a) :
    ∑ z ∈ Z, |∏ P ∈ π.parts, part i j ν R (place A.p (A.w ∘ r) z) P| * bonus (R/W)^a ≤
      (Box.rate (l^4) W C Y / unit i j ν R)^#D * Mixed.volume W ^ #(D ∩ shifted f n) := by
  have hv := Box.volume_nonneg W
  have hr := Box.rate_nonneg (l^4) W C Y
  have hy := Box.unit_nonneg i j ν R
  by_cases hc : ∀ P ∈ π.parts, ¬ Within group P
  · simp only [Box.scale hc,abs_div,abs_pow,abs_of_nonneg hy,div_pow,div_mul_eq_mul_div,← sum_div]
    exact div_le_div_of_nonneg_right (term_sum hf h hs hI hm hd π hc hp) (by positivity)
  · simp only [Box.scale_zero hc,abs_zero,zero_mul,sum_const_zero]
    positivity

theorem connected_sum (hf : Box.Fiber A K W r D u Z) (h : A.Good g W R k K ε b)
    (hs : Size l (R/W)) (hI : Block.Input i j ν (l^4) W g C Y) (hm : Marked i j ν l W R g Y)
    (hd : 2 * #D ≤ l)
    (hp : ∀ z ∈ Z, ∀ π : Finpartition (ends D), Linked Prod.fst D π.parts →
      Spread R W (place A.p (A.w ∘ r) z) π a) :
    ∑ z ∈ Z, |connected i j ν R A.p (A.w ∘ r) z D * bonus (R/W)^a| ≤
      Test.rate i j ν R (l^4) W C Y #D ^ #D * Mixed.volume W ^ #(D ∩ shifted f n) := by
  let U := (Box.rate (l^4) W C Y / unit i j ν R)^#D * Mixed.volume W ^ #(D ∩ shifted f n)
  have hu : 0 ≤ U := by
    have := Box.rate_nonneg (l^4) W C Y
    have := Box.volume_nonneg W
    have := Box.unit_nonneg i j ν R
    unfold U
    positivity
  have hb := pow_nonneg (zero_le_one.trans (bonus_one hs.ratio.le)) a
  simp only [abs_mul,abs_of_nonneg hb,connected,linked]
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb).trans ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine le_trans (b := ∑ _π : Finpartition (ends D), U) (sum_le_sum fun π _ => ?_) ?_
  · by_cases hπ : Linked Prod.fst D π.parts
    · simp only [ite_eq_left hπ]
      exact part_sum hf h hs hI hm hd π fun z hz => hp z hz π hπ
    · simp only [ite_eq_right hπ,abs_zero,zero_mul,sum_const_zero]
      exact hu
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Table.Partition.card_partition_le (ends D)) hu).trans_eq ?_
  rw [Box.card_ends,pow_mul,Test.rate,mul_pow,mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Chance
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Low

import Mathlib.Data.Nat.Choose.Bounds

/-! Low blocks and normal marks. A deleted mark has just one test, independently
of the number of normal intervals. A retained mark has a summable width factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

open Table.Partition (size size_nonneg size_sq)

variable {W V : Type} {r R : ℕ} {S : Finset Site} {e : Fin r} {B : Finset (Fin r)}
  {a u : ℝ}

/-- The subblocks up to the third order. -/
def small (r : ℕ) : Finset (Finset (Fin r)) := {B | #B ≤ 3}

theorem small_iff : B ∈ small r ↔ #B ≤ 3 := by simp [small]

theorem small_count (hr : 1 ≤ r) : (#(small r) : ℝ) ≤ 4 * (r:ℝ)^3 := by
  have h : small r ⊆ (range 4).biUnion fun k => powersetCard k (univ : Finset (Fin r)) := by
    intro B hB
    exact mem_biUnion.mpr ⟨#B,mem_range.mpr (Nat.lt_succ_of_le (small_iff.mp hB)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hc : #(small r) ≤ 4*r^3 := by
    refine ((card_le_card h).trans card_biUnion_le).trans ?_
    refine (sum_le_sum (g := fun _ => r^3) ?_).trans_eq ?_
    · intro k hk
      rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow _ _).trans (pow_le_pow_right₀ hr (Nat.le_of_lt_succ (mem_range.mp hk)))
    rw [sum_const,card_range,smul_eq_mul]
  exact_mod_cast hc

theorem Usually.low [Fintype W] {T : Schatten.Tree W} {F : Finset (Fin r) → W → Prop}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (h : ∀ B, #B ≤ 3 → Usually T (F B) a) :
    Usually T (fun ω => ∀ B, #B ≤ 3 → F B ω) (4 * (r:ℝ)^3 * a) := by
  have h₁ := Usually.all (s := small r) fun B hB => h B (small_iff.mp hB)
  simp only [small_iff,sum_const,nsmul_eq_mul] at h₁
  exact h₁.mono (mul_le_mul_of_nonneg_right (small_count hr) ha)

theorem Usually.index [Fintype W] {T : Schatten.Tree W} {F : Index R → W → Prop}
    (hR : 0 < R) (ha : 0 ≤ a) (h : ∀ z, Usually T (F z) (a * factor e (Index.width z ^ 3) B))
    (he : e ∉ B → ∀ i j ω, F i ω → F j ω) :
    Usually T (fun ω => ∀ z, F z ω) (a * 128) := by
  by_cases hb : e ∈ B
  · exact Usually.band ha fun z => by simpa only [factor,ite_eq_left hb] using h z
  let z : Index R := ⟨⟨0,hR⟩,0⟩
  refine ((h z).imp fun ω hω j => he hb z j ω hω).mono ?_
  rw [factor,ite_eq_right hb]
  exact mul_le_mul_of_nonneg_left (by norm_num) ha

theorem factor_rpow (e : Fin r) (B : Finset (Fin r)) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    factor e (u ^ b) B ≤ factor e (u ^ a) B := by
  unfold factor
  split_ifs
  · exact Real.rpow_le_rpow_of_exponent_ge hu hu' hab
  exact le_rfl

theorem factor_pos (e : Fin r) (B : Finset (Fin r)) (hu : 0 < u) :
    0 < factor e u B := by unfold factor; split_ifs <;> positivity

theorem factor_mul (e : Fin r) (B : Finset (Fin r)) (a b : ℝ) :
    factor e a B * factor e b B = factor e (a*b) B := by unfold factor; split_ifs <;> simp

theorem Usually.label [Fintype W] {T : Schatten.Tree W} {X : W → ℝ} {b y : ℝ}
    (hb : 0 < b) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : u ≤ 1)
    (h : T.moment 2000 X ≤ b * (y * factor e (u^(1/500:ℝ)) B)) :
    Usually T (fun ω => X ω ≤ b) (y ^ (2000:ℕ) * factor e (u^3) B) := by
  by_cases he : e ∈ B
  · simp only [factor,ite_eq_left he] at h ⊢
    exact Usually.marked hb hy hu hv h
  simp only [factor,ite_eq_right he,mul_one] at h ⊢
  exact Usually.markov hb hy h

theorem mask_irrel {A : ℝ} {p : ℤ} {I J : Set ↥S} (h : e ∉ B) (x : ↥B → ↥S) :
    mask (slots A R p e I) B x = mask (slots A R p e J) B x := by
  have he (i : ↥B) : i.val ≠ e := fun hi => h (hi ▸ i.2)
  simp only [mask,slots,he,false_implies,and_true]

namespace Trial

variable {N : ℕ+} {K : ℕ} (T : Trial N S K r)

abbrev H : ℕ := T.stop+1

theorem H_le : T.H ≤ K := T.last

theorem band_one : band S 0 1 T.R = Set.univ := by
  ext x
  have hx := T.slab x
  simp only [band,Set.mem_ofPred_eq,Int.cast_zero,zero_add,one_mul,Set.mem_univ,iff_true]
  exact ⟨hx.1,by exact_mod_cast hx.2⟩

theorem width_one : 1 / (T.R:ℝ) ≤ 1 := by
  have hr : (1:ℝ) ≤ T.R := by exact_mod_cast T.Rpos
  exact (div_le_one (by linarith)).mpr hr

theorem M_irrel (h : e ∉ B) (I J : Set ↥S) : T.M e I B = T.M e J B := by
  funext k ξ x
  rw [M,M,low,low,position,position,mask_irrel h (J := J)]

theorem Z_irrel (h : e ∉ B) (I J : Set ↥S) (E : (SpinConfiguration N → ℝ) → ℝ) :
    T.Z E e I B = T.Z E e J B := by
  funext x ω
  rw [Z,Z,table,table,position,position,mask_irrel h (J := J)]

theorem M_closed (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) :
    Closed T.tree T.H (T.M e I B) := by
  intro x k hk ξ
  simp only [tree,T.P.tree_cond T.reg,M,low]
  rw [Protocol.cond_smul,T.P.cond_cond T.reg hk]

theorem M_mono {I J : Set ↥S} (h : I ⊆ J) (e : Fin r) (B : Finset (Fin r)) (k : ℕ) (ξ : Record K) :
    size (T.M e I B k ξ) ≤ size (T.M e J B k ξ) := by
  refine le_of_pow_le_pow_left₀ (show 2 ≠ 0 from two_ne_zero) (size_nonneg _) ?_
  rw [size_sq,size_sq]
  refine sum_le_sum fun x _ => ?_
  have he : (∀ i : ↥B, T.position e I i (x i)) → ∀ i : ↥B, T.position e J i (x i) :=
    fun g i => ⟨(g i).1,(g i).2.1,fun hi => h ((g i).2.2 hi)⟩
  by_cases h' : ∀ i : ↥B, T.position e I i (x i)
  · simp only [M,low,mask,ite_eq_left h',ite_eq_left (he h'),le_refl]
  simp only [M,low,mask,ite_eq_right h',zero_mul,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem M_sub_mono (e : Fin r) (I : Set ↥S) (B : Finset (Fin r)) (k l : ℕ) (ξ : Record K) :
    size (fun x => T.M e I B k ξ x - T.M e I B l ξ x) ≤
      size (fun x => T.M e Set.univ B k ξ x - T.M e Set.univ B l ξ x) := by
  refine le_of_pow_le_pow_left₀ (show 2 ≠ 0 from two_ne_zero) (size_nonneg _) ?_
  rw [size_sq,size_sq]
  refine sum_le_sum fun x _ => ?_
  have he : (∀ i : ↥B, T.position e I i (x i)) → ∀ i : ↥B, T.position e Set.univ i (x i) :=
    fun g i => ⟨(g i).1,(g i).2.1,fun _ => Set.mem_univ _⟩
  by_cases h' : ∀ i : ↥B, T.position e I i (x i)
  · simp only [M,low,mask,ite_eq_left h',ite_eq_left (he h'),le_refl]
  simp only [M,low,mask,ite_eq_right h',zero_mul,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end

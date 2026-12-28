module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A private block step preserves the separation factor because
both radii can be scaled by b before applying the input estimate.
No independence of the input letters is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

open Reference Reading Finset UniqueCFT.Report Filter Erase
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} {K : Channel b A}
    {V : Finset Site} {r D : ℕ}

def Interior (K : Channel b A) : Prop := ∀ j ∈ K.cell, ∀ k, 2 * |j k| < (b:ℤ)

theorem Interior.inner (hc : Interior K) (hb : 0 < b) {x : Site} (hx : x ∈ box r)
    (j : ↥K.cell) : b • x + j.val ∈ box (b*(r+1)-1) := by
  rw [box_mem_iff] at hx ⊢
  intro k
  have hj := hc _ j.property k
  change _ ≤ b • x k + j.val k ∧ b • x k + j.val k ≤ _
  rw [nsmul_eq_mul,Nat.cast_sub (Nat.mul_pos hb (Nat.succ_pos r))]
  push_cast
  have h₀ := Int.natCast_nonneg b
  have hl := mul_le_mul_of_nonneg_left (hx k).1 h₀
  have hu := mul_le_mul_of_nonneg_left (hx k).2 h₀
  constructor <;> linarith only [hj,hl,hu,le_abs_self (j.val k),neg_le_abs (j.val k)]

theorem Interior.outer (hc : Interior K) {x : Site} (hx : x ∉ box D)
    (j : ↥K.cell) : b • x + j.val ∉ box (b*D) := by
  rw [box_mem_iff] at hx ⊢
  intro he
  apply hx
  intro k
  have hj := hc _ j.property k
  have hm : -((b*D:ℕ):ℤ) ≤ b • x k + j.val k ∧ b • x k + j.val k ≤ ((b*D:ℕ):ℤ) := he k
  rw [nsmul_eq_mul,Nat.cast_mul] at hm
  have h₀ := Int.natCast_nonneg b
  constructor
  · by_contra! h
    have hu := mul_le_mul_of_nonneg_left (show x k + 1 ≤ -(D:ℤ) by omega) h₀
    linarith only [hu,hj,hm.1,le_abs_self (j.val k)]
  by_contra! h
  have hl := mul_le_mul_of_nonneg_left (show (D:ℤ) + 1 ≤ x k by omega) h₀
  linarith only [hl,hj,hm.2,neg_le_abs (j.val k)]

def pull (K : Channel b A) (V : Finset Site) (f : (↥V → A) → ℝ)
    (x : ↥(K.support V) → A) := (K.block V x).mean f

theorem reads {U : Finset (↥V)} {W : Finset (↥(K.support V))} {f : (↥V → A) → ℝ}
    (hf : Reads U f) (h : ∀ i ∈ U, ∀ j, K.address i j ∈ W) :
    Reads W (pull K V f) := by
  intro x y he
  exact Law.array_local (p := fun i => K.rule (x ∘ K.address i))
    (q := fun i => K.rule (y ∘ K.address i)) hf
    fun i hi => congrArg K.rule (funext fun j => he _ (h i hi j))

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A} {C : ℝ}

theorem mean_push (K : Channel b A) (q : Letters A) (V : Finset Site) (f : (↥V → A) → ℝ) :
    mean (K.push q) V f = mean q (K.support V) (pull K V f) := by
  simp only [mean,K.update,pull,Law.mean,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem second_push (K : Channel b A) (q : Letters A) (V : Finset Site) (f : (↥V → A) → ℝ) :
    second q (K.support V) (pull K V f) ≤ second (K.push q) V f := by
  rw [second,second,mean_push]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  exact (sq_abs ((K.block V x).mean f)).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) ((K.block V x).abs_mean_le f) 2).trans (jensen _ _))

theorem Bound.push (h : Bound q C) (hC : 0 ≤ C) (hc : Interior K) (hb : 0 < b) :
    Bound (K.push q) C := by
  intro n D hD hn V f g hf hg
  have hu : Reads (protectedSites (K.support V) (box (b*(n+1)-1))) (pull K V f) :=
    reads hf fun i hi j => mem_filter.mpr
      ⟨mem_univ _,hc.inner hb (mem_filter.mp hi).2 j⟩
  have hv : Reads (protectedSites (K.support V) (box (b*D)))ᶜ (pull K V g) := by
    refine reads hg fun i hi j => mem_compl.mpr fun hj => ?_
    have hp : i.val ∉ box D := fun hm => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hm⟩)
    exact hc.outer hp j (mem_filter.mp hj).2
  have hh : Disjoint (protectedSites V (box n)) (protectedSites V (box D))ᶜ := disjoint hn.le _
  have he : pull K V (fun x => f x * g x) = fun x => pull K V f x * pull K V g x :=
    funext fun x => Law.array_disjoint hf hg hh (fun i => K.rule (x ∘ K.address i))
  have hm := h (b*(n+1)-1) (b*D) (Nat.mul_pos hb hD) (by
    have ht := Nat.mul_le_mul_left b (show n+1 ≤ D from hn)
    have hx := Nat.mul_pos hb (Nat.succ_pos n)
    exact (Nat.sub_lt hx (by decide : 0 < 1)).trans_le ht) _ _ _ hu hv
  have hr : (((b*(n+1)-1:ℕ):ℝ)+1) / ((b*D:ℕ):ℝ) = (n+1:ℝ)/D := by
    rw [Nat.cast_sub (Nat.mul_pos hb (Nat.succ_pos n))]
    push_cast
    rw [sub_add_cancel,mul_div_mul_left _ _ (by exact_mod_cast hb.ne' : (b:ℝ) ≠ 0)]
  rw [Cross,hr] at hm
  rw [Cross,mean_push,mean_push,mean_push,he]
  exact hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left (second_push K q V f) (by positivity))
    (second_push K q V g) (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

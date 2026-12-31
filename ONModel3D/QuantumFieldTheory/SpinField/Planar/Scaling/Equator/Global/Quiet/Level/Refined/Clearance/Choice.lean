module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Pair
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the slit radius from a finite arithmetic progression.
A bad radial value, or one side of a nearly incident pair, can
rule out at most one member. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

def count (n : ℕ) := n*3 + n*(n*2)

def width (n : ℕ) : ℝ := 1/(512*((count n : ℝ)+1))

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_le (n : ℕ) : width n ≤ 1/512 := by
  unfold width
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) (count n)])

theorem select {ι : Type*} [Fintype ι] (hm : Fintype.card ι ≤ count n)
    (hs : 0 < s) {P : ι → ℝ → Prop}
    (h : ∀ i x y, P i x → P i y → |x-y| ≤ 5*(width n*s)) :
    ∃ ρ ∈ Ioo (s/8) (3*s/16), ∀ i, ¬ P i ρ := by
  let k := count n
  let u := width n*s
  have hu : 0 < u := mul_pos (width_pos _) hs
  let v (i : Fin (k+1)) : ℝ := s/8 + ((i.val:ℝ)+1)*8*u
  have hv (i : Fin (k+1)) : v i ∈ Ioo (s/8) (3*s/16) := by
    have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have he : ((k:ℝ)+1)*512*u = s := by
      unfold u width k
      field_simp
    unfold v
    exact ⟨lt_add_of_pos_right _ (by positivity),
      by linarith only [mul_le_mul_of_nonneg_right hi hu.le,he,hs]⟩
  by_contra! hn
  choose f hf using fun i => hn (v i) (hv i)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hm)
  have ht := hf i
  rw [he] at ht
  have hw : |v i-v j| ≤ 5*u := h _ _ _ ht (hf j)
  unfold v at hw
  rcases hij.lt_or_gt with hh|hh
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hh
    linarith only [hu,(abs_le.mp hw).1,mul_le_mul_of_nonneg_right hi hu.le]
  have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hh
  linarith only [hu,(abs_le.mp hw).2,mul_le_mul_of_nonneg_right hi hu.le]

def endpoint (c : ℂ) (i : ℂ × ℝ) : Fin 3 → ℝ
  | 0 => dist i.1 c + i.2
  | 1 => dist i.1 c - i.2
  | _ => i.2 - dist i.1 c

structure Clear (L : Finset (ℂ × ℝ)) (s a ρ : ℝ) (c : ℂ) : Prop where
  mid : ρ ∈ Ioo (s/8) (3*s/16)
  edge : ∀ i ∈ L, ∀ k, 2*(a*s) ≤ |ρ-endpoint c i k|
  apart : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ x, Near i j s x → 2*(a*s) ≤ |ρ-dist x c|

theorem choice (f : Fine s (width n) R) (g : Family L s R n) (c : ℂ) :
    ∃ ρ, Clear L s (width n) ρ c := by
  let u := width n*s
  let I := (↥L × Fin 3) ⊕ (↥L × ↥L × Bool)
  let P : I → ℝ → Prop := Sum.elim
    (fun v r => |r-endpoint c v.1.val v.2| < 2*u)
    (fun v r => v.1.val ≠ v.2.1.val ∧ ∃ x,
      Near v.1.val v.2.1.val s x ∧ side v.1.val.1 v.2.1.val.1 x = v.2.2 ∧ |r-dist x c| < 2*u)
  have hm : Fintype.card I ≤ count n := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
      Fintype.card_bool,count]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ g.count)
      (Nat.mul_le_mul g.count (Nat.mul_le_mul_right _ g.count))
  have hu := mul_pos f.width f.pos
  obtain ⟨ρ,hρ,h⟩ := select (P := P) hm f.pos (by
    rintro (⟨i,k⟩|⟨i,j,b⟩) r t hr ht
    · change |r-endpoint c i.val k| < 2*u at hr
      change |t-endpoint c i.val k| < 2*u at ht
      change 0 < u at hu
      change |r-t| ≤ 5*u
      rw [abs_le]
      constructor <;> linarith only [abs_lt.mp hr,abs_lt.mp ht,hu]
    obtain ⟨hne,x,hx,hb,hr⟩ := hr
    obtain ⟨_,z,hz,hb',ht⟩ := ht
    have hd := hx.diameter hz f (g.gap _ i.property _ j.property hne)
      (g.upper _ i.property) (g.upper _ j.property) (hb.trans hb'.symm)
    have he : |dist x c-dist z c| ≤ u := (abs_dist_sub_le ..).trans hd
    change |r-t| ≤ 5*u
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hr,abs_lt.mp ht,abs_le.mp he])
  exact ⟨ρ,hρ,fun i hi k => le_of_not_gt (h (.inl (⟨i,hi⟩,k))),
    fun i hi j hj hn x hx => le_of_not_gt fun hh =>
      h (.inr (⟨i,hi⟩,⟨j,hj⟩,side i.1 j.1 x)) ⟨hn,x,hx,rfl,hh⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

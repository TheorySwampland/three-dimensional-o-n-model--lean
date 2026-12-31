module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Ruler
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A possible collision is indexed by one old circle, one new
axis and a positive level. It excludes at most one candidate on a
suitable arithmetic progression of spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Metric Set Filter
open Refined.Section (Axis)
open Refined.Reading (axisCenter)
open scoped Classical Topology

variable {V : Set ℂ} {φ : ℂ → ℂ} {F : Pencil} {s a b R u : ℝ} {K : Finset (ℂ × ℝ)}

abbrev LevelIndex (s : ℝ) := Fin 3 × Fin (⌊12/s⌋₊+1)
abbrev Obstacle (s : ℝ) (K : Finset (ℂ × ℝ)) := ↥K ⊕ LevelIndex s
abbrev Test (s : ℝ) (K : Finset (ℂ × ℝ)) := Obstacle s K × LevelIndex s

def old (s a : ℝ) (K : Finset (ℂ × ℝ)) : Obstacle s K → ℂ × ℝ :=
  Sum.elim Subtype.val (fun j => (axisCenter j.1,j.2.val*a))

def hit (K : Finset (ℂ × ℝ)) (F : Pencil) (s a : ℝ) (i : Test s K) (b : ℝ) : Prop :=
  let c := axisCenter i.2.1
  let k := i.2.2.val
  Axis c ∧ 0 < k ∧ (k:ℝ)*b ∈ Ioc (0:ℝ) 12 ∧
    dist (old s a K i.1) (F c (k*b)) < s^4

theorem hit_width (g : Ruler V φ F) (K : Finset (ℂ × ℝ)) (s a : ℝ) (i : Test s K)
    (b t : ℝ) (hb : hit K F s a i b) (ht : hit K F s a i t) : |b-t| ≤ 4*s^4 := by
  obtain ⟨hc,hk,hv,hd⟩ := hb
  obtain ⟨_,_,hw,he⟩ := ht
  have hh := g.spread _ hc _ hv _ hw
  have hl : 1 ≤ (i.2.2.val:ℝ) := by exact_mod_cast (show 1 ≤ i.2.2.val from hk)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  have hu := dist_triangle_left (F (axisCenter i.2.1) (i.2.2.val*b))
    (F (axisCenter i.2.1) (i.2.2.val*t)) (old s a K i.1)
  exact (le_mul_of_one_le_left (abs_nonneg _) hl).trans (hh.trans (by linarith only [hd,he,hu]))

theorem encode {c : ℂ} {k : ℕ} (hs : 0 < s) (ha : s ≤ a) (hc : Axis c)
    (hv : (k:ℝ)*a ∈ Ioc (0:ℝ) 12) :
    ∃ j : LevelIndex s, axisCenter j.1 = c ∧ j.2.val = k := by
  obtain ⟨l,hl⟩ := Section.axis_index hc
  have hk : k ≤ ⌊12/s⌋₊ := Nat.le_floor ((le_div_iff₀ hs).mpr
    ((mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)).trans hv.2))
  exact ⟨(l,⟨k,Nat.lt_succ_of_le hk⟩),hl,rfl⟩

theorem no_hit (hs : 0 < s) (ha : s ≤ a) (hb : s ≤ b) (h : ∀ i, ¬hit K F s a i b) :
    ∀ i ∈ source K a, ∀ j ∈ drawnAt F b, s^4 ≤ dist i j := by
  rintro i hi _ ⟨c,hc,k,hk,hv,rfl⟩
  have hi' : ∃ l, old s a K l = i := by
    rcases hi with hi|⟨d,hd,n,_,hw,rfl⟩
    · exact ⟨.inl ⟨i,hi⟩,rfl⟩
    obtain ⟨m,hm,hn⟩ := encode hs ha hd hw
    exact ⟨.inr m,by simp [old,hm,hn,straight]⟩
  obtain ⟨l,rfl⟩ := hi'
  obtain ⟨j,rfl,rfl⟩ := encode hs hb hc hv
  exact le_of_not_gt fun hn => h (l,j) ⟨hc,hk,hv,hn⟩

theorem count (hs : 0 < s) (hu : s ≤ 1) (K : Finset (ℂ × ℝ)) :
    (Fintype.card (Test s K):ℝ)*s^2 ≤ (K.card+39:ℝ)*39 := by
  have hh : (Fintype.card (LevelIndex s):ℝ)*s ≤ 39 := by
    simp only [LevelIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat]
    linarith only [hu,(le_div_iff₀ hs).mp (Nat.floor_le (by positivity : 0 ≤ 12/s))]
  have h₁ : (Fintype.card (Obstacle s K):ℝ)*s ≤ (K.card:ℝ) + 39 := by
    rw [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hu) hh
  rw [Fintype.card_prod,Nat.cast_mul,show ∀ x y : ℝ, x*y*s^2 = x*s*(y*s) from fun _ _ => by ring]
  exact mul_le_mul h₁ hh (by positivity) (by positivity)

theorem dodge {ι : Type} [Fintype ι] {P : ι → ℝ → Prop}
    (hs : 0 < s) (hc : (Fintype.card ι:ℝ)*s^3 ≤ 1/5)
    (h : ∀ i b t, P i b → P i t → |b-t| ≤ 4*s^4) :
    ∃ b ∈ Icc s (2*s), ∀ i, ¬P i b := by
  let N := Fintype.card ι
  let v (j : Fin (N+1)) := s + (j.val:ℝ)*(5*s^4)
  have hv (j : Fin (N+1)) : v j ∈ Icc s (2*s) := by
    have hj : (j.val:ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    unfold v
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    linarith only [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 5*s^4),mul_le_mul_of_nonneg_right hc hs.le]
  by_contra! hn
  choose f hf using fun j => hn (v j) (hv j)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have ht := hf i
  rw [he] at ht
  have hw := abs_le.mp (h _ _ _ ht (hf j))
  unfold v at hw
  have hp : 0 < s^4 := by positivity
  rcases hij.lt_or_gt with hh|hh
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hh
    linarith only [hp,hw.1,mul_le_mul_of_nonneg_right hi hp.le]
  have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hh
  linarith only [hp,hw.2,mul_le_mul_of_nonneg_right hi hp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end

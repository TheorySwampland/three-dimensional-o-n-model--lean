module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Obtain a normalized continuous reading and its near-linear
variation on every fixed multiple of the logarithmic scale. Only
the actual two-law report moments enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

open Asymptotics Real Filter Finset
open scoped Topology

open scoped Classical

namespace Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Tower E} {N : ℕ} {f : E} {a b : ℝ}

/-- The two finite marginal identities for a conditional average
below the first level at which the word is visible. -/
def Conditional (T : Tower E) (N : ℕ) (f : E) : Prop :=
  ∀ n < N, ∀ y ∈ (T.law n).atoms, 0 < (T.law n).q y ∧
    (∑ x ∈ (T.law (n+1)).atoms with T.parent n x = y, (T.law (n+1)).q x) =
      (T.law n).q y ∧
    (T.law n).q y * T.read n y f =
      ∑ x ∈ (T.law (n+1)).atoms with T.parent n x = y,
        (T.law (n+1)).q x * T.read (n+1) x f

/-- A word on the true records at and above a finite level. Its
indicator is unchanged by forgetting every higher shell. -/
def Visible (T : Tower E) (N : ℕ) (f : E) (a b : ℝ) : Prop :=
  T.Conditional N f ∧ ∃ J : ∀ n, (T.law n).Ω → Prop,
    (∀ n ≥ N, ∀ x ∈ (T.law n).atoms, T.read n x f = if J n x then 1 else 0) ∧
    (∀ n ≥ N, ∀ x ∈ (T.law (n+1)).atoms, J (n+1) x ↔ J n (T.parent n x)) ∧
    (∑ x ∈ (T.law N).atoms with J N x, (T.law N).p x) = a ∧
    (∑ x ∈ (T.law N).atoms with J N x, (T.law N).q x) = b

theorem Visible.range (h : T.Visible N f a b) {n : ℕ} (hn : n ≤ N) :
    ∀ y ∈ (T.law n).atoms, 0 ≤ T.read n y f ∧ T.read n y f ≤ 1 := by
  induction hn using Nat.decreasingInduction with
  | self =>
    intro y hy
    obtain ⟨_,J,hJ,_⟩ := h
    rw [hJ N le_rfl y hy]
    split <;> norm_num
  | of_succ n hn ih =>
    intro y hy
    obtain ⟨hp,hq,he⟩ := h.1 n hn y hy
    constructor
    · apply le_of_mul_le_mul_left _ hp
      rw [mul_zero,he]
      refine sum_nonneg fun x hx => ?_
      have hv := (mem_filter.mp hx).1
      exact mul_nonneg ((T.law _).right _ hv) (ih _ hv).1
    apply le_of_mul_le_mul_left _ hp
    rw [mul_one,he,← hq]
    refine sum_le_sum fun x hx => ?_
    have hv := (mem_filter.mp hx).1
    exact mul_le_of_le_one_right ((T.law _).right _ hv) (ih _ hv).2

theorem Visible.bound (h : T.Visible N f a b) (n : ℕ) (hn : n < N)
    (x : (T.law (n+1)).Ω) (hx : x ∈ (T.law (n+1)).atoms) :
    |T.increment n x f| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := h.range hn x hx
  obtain ⟨h₃,h₄⟩ := h.range hn.le _ (T.maps n _ hx)
  rw [increment,_root_.sub_apply,abs_le]
  exact ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

theorem Visible.tail (h : T.Visible N f a b) (n : ℕ) (hn : N ≤ n)
    (x : (T.law (n+1)).Ω) (hx : x ∈ (T.law (n+1)).atoms) : T.increment n x f = 0 := by
  obtain ⟨_,J,hJ,he,_⟩ := h
  rw [increment,_root_.sub_apply,hJ _ (by omega : N ≤ n+1) _ hx,
    hJ _ hn _ (T.maps n _ hx),he n hn x hx,sub_self]

theorem Visible.full (h : T.Visible N f a b) : T.full N f = a-b := by
  obtain ⟨_,J,hJ,_,ha,hb⟩ := h
  rw [Tower.full,direct,← ha,← hb,← sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [hJ _ le_rfl _ hx]
  split <;> simp

theorem Visible.bias (h : T.Visible N f a b) {w : ℕ → ℝ} {C : ℝ}
    (H : T.Control w C) (k : ℕ) :
    |H.correction f - (a-b)| ≤ 2 * 3^k * ∑ n ∈ Finset.range N, (T.law (n+1)).moment k := by
  simpa only [h.full,mul_one] using H.cylinder f h.bound h.tail k

end Tower

open Trajectory Green

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {w : ℕ → ℕ → ℝ} {C : ℝ}
    {T : ι → ℤ → Tower E} {q : ι → ℤ → E →L[ℝ] ℝ}

/-- The comparison weights may change with the moment. Only the
weight for the second moment is used in the continuity norm. -/
def Reports (l : Filter ι) (a : ι → ℝ) (T : ι → ℤ → Tower E) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ L > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ d : ι → ℤ → ℝ,
    Envelope l (fun s => L * window a s) a d ∧
    ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ L * window a s → 0 ≤ d s j ∧
      ∀ n, ((T s j).law (n+1)).moment k ≤ (w k n * d s j)^k

theorem of_local {X : Type*} [NormedAddCommGroup X] {y : ι → ℤ → X}
    {u : ι → ℤ → ℝ} {v : ι → ℝ} {M : ℕ} (hM : 0 < M)
    (hv : ∀ᶠ s in l, v s ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ L > (0:ℝ), Envelope l
      (fun s => L*window (scale (fun t => y t 0) v M) s) v (fun s j => |u s j|))
    (h : ∀ L > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ d : ι → ℤ → ℝ,
      Meet.Local l (fun s => L * window (scale (fun t => y t 0) v M) s) y u d M ∧
      ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ L * window (scale (fun t => y t 0) v M) s →
        0 ≤ d s j ∧ ∀ n, ((T s j).law (n+1)).moment k ≤ (w k n * d s j)^k) :
    Reports l (scale (fun s => y s 0) v M) T w := by
  intro L hL k hk
  obtain ⟨d,hd,he⟩ := h L hL k hk
  exact ⟨d,hd.compare hM hv (hu L hL),he⟩

theorem Reports.position (h : Reports l a T w) (ha : PositiveScale l a)
    (i : Position l a) {k : ℕ} (hk : 2 ≤ k) :
    ∃ d : ι → ℝ, Input l a d ∧ ∀ᶠ s in l, 0 ≤ d s ∧
      ∀ n, ((T s (i.val s)).law (n+1)).moment k ≤ (w k n * d s)^k := by
  obtain ⟨D,hD,hu⟩ := i.size
  have hi : ∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ (D+1)*window a s := by
    filter_upwards [hu,ha.large] with s hs ht
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans ht))
  obtain ⟨d,hd,he⟩ := h (D+1) (by positivity) k hk
  have h₁ := (he.and hi).mono (fun _ hs => hs.1 _ hs.2)
  refine ⟨fun s => d s (i.val s),?_,h₁⟩
  apply Green.input_of_envelope ha (show 0 ≤ D+1 by positivity)
  intro δ hδ
  obtain ⟨B,hB,hb⟩ := hd δ hδ
  apply IsBigO.of_bound B
  filter_upwards [h₁,hb,ha.pos,hi] with s hs ht hp hj
  rw [Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (mul_nonneg hp.le (exp_pos _).le),← mul_assoc]
  exact (ht _ hj).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hδ.le)) (mul_nonneg hB.le hp.le))

/-- Only finitely many coarse reports are required to restore a
fixed word. The moment order is chosen before the visit limit. -/
theorem Reports.fixed (h : Reports l a T w) (ha : PositiveScale l a) (i : ℤ)
    (n N : ℕ) :
    (fun s => ((T s i).law (n+1)).moment (2*(N+1))) =O[l] fun s => a s ^ N := by
  let k := 2*(N+1)
  obtain ⟨d,hd,he⟩ := h.position ha (Position.fixed ha i) (show 2 ≤ k by unfold k; omega)
  have hh : (fun s => ((T s i).law (n+1)).moment k) =O[l] fun s => (w k n * d s)^k := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [he] with s hs
    have hn : 0 ≤ ((T s i).law (n+1)).moment k := by
      refine sum_nonneg fun x hx => ?_
      have hp := ((T s i).law (n+1)).left x hx
      have hq := ((T s i).law (n+1)).right x hx
      positivity
    rw [Real.norm_of_nonneg hn]
    exact hs.2 n
  have ht := (((hd (1/2) (by norm_num)).const_mul_left (w k n)).pow k).congr_right
    (rate_pow a (1-1/2) k)
  refine hh.trans (ht.trans ((rate_mono ha (b := (N:ℝ)) ?_).trans
    (ha.exponent N (Eventually.of_forall fun _ => le_rfl))))
  unfold k
  push_cast
  linarith

def corrected {ω : ℕ → ℝ} (q : ι → ℤ → E →L[ℝ] ℝ)
    (H : ∀ s i, (T s i).Control ω C) (s : ι) (i : ℤ) :=
  q s i + (H s i).correction

theorem normalized {ω : ℕ → ℝ} (H : ∀ s i, (T s i).Control ω C)
    {e : E} (hq : ∀ s i, q s i e = 1)
    (ht : ∀ s i n x, x ∈ ((T s i).law n).atoms → (T s i).read n x e = 1)
    (s : ι) (i : ℤ) : corrected q H s i e = 1 := by
  rw [corrected,_root_.add_apply,hq,(H s i).constant (ht s i),add_zero]

theorem Reports.input (h : Reports l a T w) (ha : PositiveScale l a)
    (H : ∀ s i, (T s i).Control (w 2) C) (q : ι → ℤ → E →L[ℝ] ℝ) (i : Position l a) :
    Input l a (fun s => corrected q H s (i.val s) - q s (i.val s)) := by
  obtain ⟨d,hd,he⟩ := h.position ha i (le_refl 2)
  intro ε hε
  refine IsBigO.trans ?_ (hd ε hε)
  apply IsBigO.of_bound (6*C)
  filter_upwards [he] with s hs
  rw [corrected,add_sub_cancel_left,Real.norm_of_nonneg hs.1]
  exact ((H s _).bound hs.1 hs.2).trans_eq (mul_right_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

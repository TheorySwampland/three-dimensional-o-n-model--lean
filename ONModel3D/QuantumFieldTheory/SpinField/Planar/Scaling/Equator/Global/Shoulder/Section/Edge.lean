module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Section.Definition
import Mathlib.Tactic.Linarith

/-! # Affine margins on the already read and the unread shoulders -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section

open Set Tent
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

private theorem regular (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hd : 0 < d) (hL : d ≤ L) (hσ : σ = 1 ∨ σ = -1)
    {A : ℝ} (ha : |A| ≤ M) (j i : ℕ)
    (hr : ∀ v, |v-u| ≤ scale d j/128 →
      σ*(v-x) ∈ Ico (node d i) (node d (i+1)) ∧
      base f L d M x j v = graph f L d A x v) :
    Regular .affine (K+2*M+K) (factor K M*scale d j) (scale d j/128) (base f L d M x j) u := by
  obtain ⟨m,hm,he⟩ := affine h hK hd hL i hσ ha
  obtain ⟨hu,hu'⟩ := hr u (by rw [sub_self,abs_zero]; exact div_nonneg (scale_pos hd j).le (by norm_num))
  refine ⟨m,hm,?_⟩
  intro v hv
  obtain ⟨hv,hv'⟩ := hr (u+v) (by rw [add_sub_cancel_left,abs_le]; exact hv)
  rw [hu',hv',he _ _ hv hu,add_sub_cancel_left]

private theorem dist (hσ : σ = 1 ∨ σ = -1) {v : ℝ} (hv : 0 ≤ σ*(v-x)) :
    |v-x| = σ*(v-x) := by
  rw [← abs_of_nonneg hv,abs_mul]
  rcases hσ with rfl|rfl <;> simp

private theorem outer (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1)
    (hu : σ*(u-x) = node d j + 5*scale d j/8) :
    Regular .affine (K+2*M+K) (factor K M*scale d j) (scale d j/128) (base f L d M x j) u := by
  have hm : 0 ≤ M := by linarith only [hM,hK]
  refine regular h hK hd hL hσ (A := -M) (by rw [abs_neg,abs_of_nonneg hm]) j (j+1) ?_
  intro v hv
  have ht := scale_pos hd j
  have hl := node_step d j
  have hh := node_step d (j+1)
  rw [scale_succ] at hh
  have hb : σ*(v-x) ∈ Ico (node d (j+1)) (node d (j+1+1)) := by
    obtain ⟨ha,hb⟩ := abs_le.mp hv
    rcases hσ with rfl|rfl <;> constructor <;> linarith only [ht,hu,hl,hh,ha,hb]
  have he := hb.1
  rw [← dist hσ ((node_nonneg hd _).trans he)] at he
  exact ⟨hb,ite_eq_right (not_lt.mpr (((node_strict hd) (Nat.lt_succ_self j)).le.trans he))⟩

private theorem inner (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1)
    (hu : σ*(u-x) = node d (j+1) - scale d (j+1)/8) :
    Regular .affine (K+2*M+K) (factor K M*scale d (j+1)) (scale d (j+1)/128)
      (base f L d M x (j+1)) u := by
  have hm : 0 ≤ M := by linarith only [hM,hK]
  refine regular h hK hd hL hσ (A := M) (abs_of_nonneg hm).le (j+1) j ?_
  intro v hv
  have ht := scale_pos hd j
  have hl := node_step d j
  have hh := scale_succ d j
  have hb : σ*(v-x) ∈ Ico (node d j) (node d (j+1)) := by
    obtain ⟨ha,hb⟩ := abs_le.mp hv
    rcases hσ with rfl|rfl <;> constructor <;> linarith only [ht,hu,hl,hh,ha,hb]
  have he := hb.2
  rw [← dist hσ ((node_nonneg hd _).trans hb.1)] at he
  exact ⟨hb,ite_eq_left he⟩

theorem edges (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1) :
    Regular .affine (K+2*M+K) (factor K M*scale d j) (scale d j/128)
      (base f L d M x j) (center x d j σ - width d j) ∧
    Regular .affine (K+2*M+K) (factor K M*scale d j) (scale d j/128)
      (base f L d M x j) (center x d j σ + width d j) := by
  cases j with
  | zero =>
    exact ⟨outer h hK hM hd hL 0 (σ := -1) (.inr rfl) (by simp [center,width]),
      outer h hK hM hd hL 0 (σ := 1) (.inl rfl) (by simp [center,width])⟩
  | succ j =>
    rcases hσ with rfl|rfl
    · exact ⟨inner h hK hM hd hL j (σ := 1) (.inl rfl) (by simp [center,width]; ring),
        outer h hK hM hd hL (j+1) (σ := 1) (.inl rfl) (by simp [center,width]; ring)⟩
    exact ⟨outer h hK hM hd hL (j+1) (σ := -1) (.inr rfl) (by simp [center,width]; ring),
      inner h hK hM hd hL j (σ := -1) (.inr rfl) (by simp [center,width]; ring)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section
end

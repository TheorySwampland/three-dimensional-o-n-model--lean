module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Locate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative net on a Lipschitz graph with a bounded coordinate interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Boundary (Net)

variable {E F : Set ℂ} {s a b t r R x y u v : ℝ} {z w c p : ℂ}


def ShortAt (E : Set ℂ) (s a : ℝ) : Prop :=
  ∃ K : Finset ℂ, Net E s K ∧ K.card * s ≤ a

theorem ShortAt.mono (h : ShortAt E s a) (hf : F ⊆ E) (hb : a ≤ b) : ShortAt F s b := by
  obtain ⟨K,hK,hc⟩ := h
  exact ⟨K,fun z hz => hK z (hf hz),hc.trans hb⟩

theorem ShortAt.union (h : ShortAt E s a) (g : ShortAt F s b) (hs : 0 < s) :
    ShortAt (E ∪ F) s (a+b) := by
  classical
  obtain ⟨I,hI,hi⟩ := h
  obtain ⟨J,hJ,hj⟩ := g
  refine ⟨I ∪ J,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨p,hp,hd⟩ := hI z hz
      exact ⟨p,Finset.mem_union_left _ hp,hd⟩
    obtain ⟨p,hp,hd⟩ := hJ z hz
    exact ⟨p,Finset.mem_union_right _ hp,hd⟩
  have hk : ((I ∪ J).card:ℝ) ≤ I.card + (J.card:ℝ) := by exact_mod_cast Finset.card_union_le I J
  linarith only [hi,hj,mul_le_mul_of_nonneg_right hk hs.le]

theorem interval_net (hs : 0 < s) (hr : s ≤ R) (f : ℂ → ℝ)
    (hb : ∀ z ∈ E, |f z-b| ≤ R) (hf : ∀ z ∈ E, ∀ w ∈ E, dist z w ≤ 2*|f z-f w|) :
    ShortAt E s (5*R) := by
  classical
  let g (z : ℂ) := (2*(f z-b+R))/s
  have pos (z : ℂ) (hz : z ∈ E) : 0 ≤ g z :=
    div_nonneg (by linarith only [(abs_le.mp (hb z hz)).1]) hs.le
  have up (z : ℂ) (hz : z ∈ E) : g z ≤ 4*R/s :=
    div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hb z hz)).2]) hs.le
  let P (n : ℕ) := ∃ z ∈ E, ⌊g z⌋₊ = n
  let q (n : ℕ) := if h : P n then h.choose else (0:ℂ)
  let K := Finset.range (⌊4*R/s⌋₊+1)
  refine ⟨K.image q,?_,?_⟩
  · intro z hz
    let n := ⌊g z⌋₊
    have hn : n ∈ K := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (up z hz)))
    have hp : P n := ⟨z,hz,rfl⟩
    have hh : q n ∈ E ∧ ⌊g (q n)⌋₊ = n := by
      unfold q
      rw [dite_eq_left hp]
      exact hp.choose_spec
    refine ⟨_,Finset.mem_image.mpr ⟨n,hn,rfl⟩,(hf z hz _ hh.1).trans ?_⟩
    have low (w : ℂ) (hw : w ∈ E) (he : ⌊g w⌋₊ = n) : n*s ≤ 2*(f w-b+R) := by
      rw [← he]
      exact (le_div_iff₀ hs).mp (Nat.floor_le (pos w hw))
    have high (w : ℂ) (he : ⌊g w⌋₊ = n) : 2*(f w-b+R) < ((n:ℝ)+1)*s := by
      rw [← he]
      exact (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
    rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
    constructor <;> linarith only [low z hz rfl,low _ hh.1 hh.2,high z rfl,high _ hh.2]
  have hm : ((K.image q).card:ℝ) ≤ K.card := Nat.cast_le.mpr Finset.card_image_le
  refine (mul_le_mul_of_nonneg_right hm hs.le).trans ?_
  rw [show K.card = ⌊4*R/s⌋₊+1 from Finset.card_range _,Nat.cast_add,Nat.cast_one]
  have hR := hs.trans_le hr
  linarith only [hr,(le_div_iff₀ hs).mp (Nat.floor_le (show 0 ≤ 4*R/s by positivity))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end

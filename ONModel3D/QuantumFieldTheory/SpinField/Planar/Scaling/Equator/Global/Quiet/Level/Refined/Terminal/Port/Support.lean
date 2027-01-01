module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Data
import Mathlib.Tactic.Linarith

/-! Four circles suffice at every intermediate stage, allowing equal polar radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

variable {F E : Set ℂ} {e : Bool} {f g : Frame}

open Loop.Ratio (radius)
variable {I : Set ℂ}

open scoped Classical

def mark (w : ℝ) (i : ℂ × ℝ) :=
  ‖i.1‖ ≤ 1 ∧ i.2 ∈ Icc (1/100:ℝ) 3 ∧ (i.1 = 0 ∨ w^3 ≤ ‖i.1‖)

def list (w : ℝ) (n : ℕ) (M : Finset (ℂ × ℝ)) :=
  M.card ≤ n ∧ (∀ i ∈ M, mark w i) ∧
    ∀ i ∈ M, ∀ j ∈ M, i ≠ j → w^3 ≤ dist i j

theorem list.add {M : Finset (ℂ × ℝ)} {n : ℕ} {i : ℂ × ℝ}
    (h : list w n M) (hi : mark w i)
    (he : ∀ j ∈ M, i ≠ j → w^3 ≤ dist i j) : list w (n+1) (insert i M) := by
  refine ⟨(Finset.card_insert_le ..).trans (Nat.succ_le_succ h.1),?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · exact hi
    exact h.2.1 j hm
  intro j hj k hk hn
  rcases Finset.mem_insert.mp hj with hj'|hj'
  · subst j
    exact he _ ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hn)) hn
  rcases Finset.mem_insert.mp hk with hk'|hk'
  · subst k
    rw [dist_comm]
    exact he _ hj' (Ne.symm hn)
  exact h.2.2 j hj' k hk' hn

theorem support {x y : ℂ} {b c m w : ℝ} {F E : Set ℂ} (hw : w ∈ tiny)
    (hx : ‖x‖ ∈ Icc (w^3) 1) (hy : ‖y‖ ∈ Icc (w^3) 1) (hd : w^3 ≤ dist x y)
    (hb : b ∈ Icc (1/100:ℝ) 3) (hc : c ∈ Icc (1/100:ℝ) 3) (hm : m ∈ Icc (1/100:ℝ) 3)
    (hg : c = m ∨ w^3 ≤ m-c)
    (hf : frontier F ∪ frontier E ⊆
      (sphere x b ∪ sphere y b) ∪ (sphere 0 c ∪ sphere 0 m)) :
    Support w F E := by
  have h₁ : list w 1 {(x,b)} := by
    refine ⟨by simp,?_,?_⟩
    · simp only [Finset.mem_singleton,forall_eq]
      exact ⟨hx.2,hb,.inr hx.1⟩
    simp
  have h₂ : list w 2 {(y,b),(x,b)} := by
    apply h₁.add ⟨hy.2,hb,.inr hy.1⟩
    intro i hi _
    rw [Finset.mem_singleton.mp hi,Prod.dist_eq]
    exact le_max_of_le_left (hd.trans_eq (dist_comm ..))
  have go (u : ℝ) (i : ℂ × ℝ) (hi : i ∈ ({(y,b),(x,b)} : Finset _)) :
      w^3 ≤ dist ((0:ℂ),u) i := by
    rw [Prod.dist_eq]
    apply le_max_of_le_left
    rcases Finset.mem_insert.mp hi with h|h
    · rw [h,dist_zero_left]; exact hy.1
    rw [Finset.mem_singleton.mp h,dist_zero_left]
    exact hx.1
  have h₃ := h₂.add (i := (0,c)) ⟨by simp,hc,.inl rfl⟩ (fun i hi _ => go c i hi)
  have h₄ : list w 4 {(0,m),(0,c),(y,b),(x,b)} := by
    apply h₃.add ⟨by simp,hm,.inl rfl⟩
    intro i hi hn
    rcases Finset.mem_insert.mp hi with h|h
    · subst i
      rcases hg with rfl|h
      · exact (hn rfl).elim
      rw [Prod.dist_eq,Real.dist_eq]
      exact le_max_of_le_right (h.trans (le_abs_self _))
    exact go m i h
  intro I ho hi
  refine ⟨ho,_,h₄.1,hi.trans (hf.trans ?_),?_,h₄.2.2⟩
  · rintro z ((hz|hz)|(hz|hz))
    · exact mem_iUnion₂.mpr ⟨(x,b),by simp,hz⟩
    · exact mem_iUnion₂.mpr ⟨(y,b),by simp,hz⟩
    · exact mem_iUnion₂.mpr ⟨(0,c),by simp,hz⟩
    exact mem_iUnion₂.mpr ⟨(0,m),by simp,hz⟩
  intro i hi'
  obtain ⟨h₀,h₅,_⟩ := h₄.2.1 i hi'
  have h₆ := pow_le_pow_left₀ hw.1.le hw.2 3
  exact ⟨h₀.trans (by norm_num [K]),by linarith only [h₆,h₅.1],h₅.2,
    .inr (by unfold K; linarith only [h₅.1])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end

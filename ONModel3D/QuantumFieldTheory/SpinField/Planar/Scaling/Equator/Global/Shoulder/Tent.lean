module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Tent.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clearance, thickness and common slope control for the two graphs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent

open Set Filter
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

theorem offset_mem (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (j : ℕ) :
    σ*node d j ∈ Icc (-d) d := by
  rw [mem_Icc,← abs_le,abs_mul,abs_of_nonneg (node_nonneg hd j)]
  rcases hσ with rfl|rfl <;> simpa only [abs_neg,abs_one,one_mul] using (node_lt hd j).le

theorem offset_length (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (j : ℕ) :
    |σ*node d j - σ*node d (j+1)| = scale d j/2 := by
  rw [abs_sub_comm,← mul_sub,abs_mul,node_step,abs_of_pos (half_pos (scale_pos hd j))]
  rcases hσ with rfl|rfl <;> simp

theorem offset_between (hσ : σ = 1 ∨ σ = -1)
    (hu : σ*(u-x) ∈ Ico (node d j) (node d (j+1))) :
    u-x ∈ uIcc (σ*node d j) (σ*node d (j+1)) := by
  obtain ⟨hl,hr⟩ := hu
  apply mem_uIcc.mpr
  rcases hσ with rfl|rfl
  · exact .inl ⟨by linarith only [hl],by linarith only [hr]⟩
  exact .inr ⟨by linarith only [hr],by linarith only [hl]⟩

theorem piece_shift (f : ℝ → ℝ) (L d A x : ℝ) (j : ℕ) (σ u : ℝ) :
    piece f L d A x j σ u =
      Chord.line (fun z => f (x+z)) L (scale d j) A
        (σ*node d j) (σ*node d (j+1)) (u-x) := by
  unfold piece Chord.line Chord.slope
  rw [add_sub_add_left_eq_sub,sub_add_eq_sub_sub u x]

theorem between (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hσ : σ = 1 ∨ σ = -1) (hu : σ*(u-x) ∈ Ico (node d j) (node d (j+1))) :
    graph f L d (-M) x u + (1+K)*(scale d j)^2/L ≤ f u ∧
      f u + (1+K)*(scale d j)^2/L ≤ graph f L d M x u := by
  rw [graph_eq hd hσ hu,graph_eq hd hσ hu,piece_shift,piece_shift]
  simpa only [add_sub_cancel] using h.between hK hM (scale_pos hd j) (scale_le hd j) hL
    (offset_mem hd hσ j) (offset_mem hd hσ (j+1)) (offset_length hd hσ j) (offset_between hσ hu)

theorem thickness (hM : 0 ≤ M) (hL : 0 < L) (hd : 0 < d)
    (hσ : σ = 1 ∨ σ = -1) (hu : σ*(u-x) ∈ Ico (node d j) (node d (j+1))) :
    graph f L d M x u - graph f L d (-M) x u ≤ 2*M*(scale d j)^2/L := by
  rw [graph_eq hd hσ hu,graph_eq hd hσ hu,piece_shift,piece_shift]
  have he : σ*node d j ≠ σ*node d (j+1) :=
    sub_ne_zero.mp (abs_pos.mp ((offset_length hd hσ j).symm ▸ half_pos (scale_pos hd j)))
  exact Chord.thickness _ hM hL he (offset_between hσ hu)

theorem affine (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hd : 0 < d) (hL : d ≤ L) (j : ℕ)
    (hσ : σ = 1 ∨ σ = -1) {A : ℝ} (ha : |A| ≤ M) :
    ∃ m : ℝ, |m| ≤ K+2*M+K ∧ ∀ u v : ℝ,
      σ*(u-x) ∈ Ico (node d j) (node d (j+1)) →
      σ*(v-x) ∈ Ico (node d j) (node d (j+1)) →
      graph f L d A x u = graph f L d A x v + m*(u-v) := by
  refine ⟨_,h.slope_le hK ((abs_nonneg _).trans ha) (scale_pos hd j) (scale_le hd j) hL
    (offset_mem hd hσ j) (offset_mem hd hσ (j+1)) (offset_length hd hσ j) ha,?_⟩
  intro u v hu hv
  rw [graph_eq hd hσ hu,graph_eq hd hσ hv,piece_shift,piece_shift,Chord.line,Chord.line]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Tent
end

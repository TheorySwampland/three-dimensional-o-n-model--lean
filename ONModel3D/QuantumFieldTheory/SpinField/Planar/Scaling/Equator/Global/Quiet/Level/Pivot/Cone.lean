module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Seam
import Mathlib.Tactic.Linarith

/-! A small cone cut out at the pivot. It contains a neighborhood
of the pivot, its rim consists of two lines and a circle, and a
one-sided height bound controls how far down it reaches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Metric Biarc
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

def cone (s g : ℝ) := ball (0:ℂ) (2*s) ∩ {z : ℂ | |z.re| - z.im < g}

theorem cone_open (s g : ℝ) : IsOpen (cone s g) :=
  isOpen_ball.inter (isOpen_lt (Complex.continuous_re.abs.sub Complex.continuous_im)
    continuous_const)

variable {s g : ℝ} {z : ℂ}

theorem cone_closure (hz : z ∈ closure (cone s g)) : |z.re| - z.im ≤ g :=
  closure_minimal (show cone s g ⊆ {w : ℂ | |w.re| - w.im ≤ g} from
    fun w h => (show |w.re| - w.im < g from h.2).le)
    (isClosed_le (Complex.continuous_re.abs.sub Complex.continuous_im) continuous_const) hz

theorem cone_inside (hp : 0 < g) (hg : g ≤ s) : ball (0:ℂ) (g/4) ⊆ cone s g := by
  intro z hz
  have hn := mem_ball_zero_iff.mp hz
  refine ⟨mem_ball_zero_iff.mpr (by linarith only [hn,hp,hg]),?_⟩
  change |z.re| - z.im < g
  linarith only [Complex.abs_re_le_norm z,(abs_le.mp (Complex.abs_im_le_norm z)).1,hp,hn]

theorem cone_size (hz : z ∈ cone s g) (hi : z.im ≤ ‖z‖/4) : ‖z‖ < 2*g := by
  have h : |z.re| - z.im < g := hz.2
  have ht := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total 0 z.im with ha|ha
  · rw [abs_of_nonneg ha] at ht
    linarith only [ht,h,hi]
  rw [abs_of_nonpos ha] at ht
  linarith only [h,ht,norm_nonneg z]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem cone_rim (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (hs : 0 < s) (g : ℝ) : Seam (planeNet G.net) (frontier (cone s g)) := by
  have h₁ := line m hr (b := 1) (c := -1) (.inl one_ne_zero) g
  have h₂ := line m hr (b := -1) (c := -1) (.inl (by norm_num)) g
  refine rim_inter m (Refined.Cell.disk m _ (mul_pos two_pos hs))
    ((h₁.union h₂).mono m ?_ isClosed_frontier)
  intro z hz
  have he : |z.re| - z.im = g :=
    frontier_lt_subset_eq (Complex.continuous_re.abs.sub Complex.continuous_im)
      continuous_const hz
  rcases le_total 0 z.re with h|h
  · left
    change 1*z.re + -1*z.im = g
    rw [abs_of_nonneg h] at he
    linarith only [he]
  right
  change -1*z.re + -1*z.im = g
  rw [abs_of_nonpos h] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

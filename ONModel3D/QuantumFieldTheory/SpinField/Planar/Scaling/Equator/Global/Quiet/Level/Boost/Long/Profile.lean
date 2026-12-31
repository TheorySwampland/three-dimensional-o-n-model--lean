module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four hemispheres give a trapezoid in the gnomonic chart
with horizontal coordinate −y₀/y₁ and height y₂/y₁. The moving
right side changes the graph only at its tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc Pivot
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped RealInnerProductSpace

variable {a b t l r p w m : ℝ} {y : Space}

def wall (a b : ℝ) : Support := ⟨triple a (-b) 1,0⟩

def patch (l r w m : ℝ) : Patch :=
  ⟨wall 0 0,wall 0 w,wall m (-m*l),wall (-m) (m*r)⟩

def profile (l r w m : ℝ) := stereo ⁻¹' (patch l r w m).below

def run (t : ℝ) (y : Space) := -y 0-t*y 1

theorem score (a b : ℝ) (y : Space) :
    (wall a b).score y = -a*y 0+b*y 1-y 2 := by
  rw [Support.score,wall,dot,Matrix.vec3_dotProduct,triple_zero,triple_one,triple_two]
  ring

theorem floor (l r w m : ℝ) (y : Space) : (patch l r w m).floor.score y = -y 2 := by
  simp only [patch,score,neg_zero,zero_mul,zero_add,zero_sub]

theorem roof (l r w m : ℝ) (y : Space) : (patch l r w m).roof.score y = w*y 1-y 2 := by
  simp only [patch,score,neg_zero,zero_mul,zero_add]

theorem left (l r w m : ℝ) (y : Space) :
    (patch l r w m).left.score y = m*run l y-y 2 := by
  rw [patch,score,run]
  ring

theorem right (l r w m : ℝ) (y : Space) :
    (patch l r w m).right.score y = -m*run r y-y 2 := by
  rw [patch,score,run]
  ring

theorem mem_below : y ∈ (patch l r w m).below ↔
    y 2 < 0 ∨ y 2 < w*y 1 ∧ y 2 < m*run l y ∧ y 2 < -m*run r y := by
  simp only [Patch.below,mem_union,mem_inter_iff,Support.lower,mem_ofPred_eq,
    floor,roof,left,right,neg_pos,sub_pos]

theorem mem_above : y ∈ (patch l r w m).above ↔
    0 < y 2 ∧ (w*y 1 < y 2 ∨ m*run l y < y 2 ∨ -m*run r y < y 2) := by
  simp only [Patch.above,mem_union,mem_inter_iff,Support.mem_reverse,
    floor,roof,left,right,neg_neg_iff_pos,sub_neg]

theorem profile_open (l r w m : ℝ) : IsOpen (profile l r w m) :=
  (patch l r w m).below_open.preimage stereo_continuous

theorem profile_rim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} (h : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ)
    (l r w m : ℝ) : Seam (planeNet G.net) (frontier (profile l r w m)) := by
  have hw (a b : ℝ) : Seam (planeNet G.net) (frontier (stereo ⁻¹' (wall a b).lower)) := by
    refine (wall a b).seam h hr ?_
    intro he
    exact one_ne_zero (congrArg (fun x : Space => x 2) he)
  unfold profile Patch.below
  rw [preimage_union,preimage_inter,preimage_inter]
  exact rim_union h (hw _ _) (rim_inter h (hw _ _) (rim_inter h (hw _ _) (hw _ _)))

theorem run_shift (y : Space) (t p : ℝ) : run (t+p) y = run t y-p*y 1 := by
  unfold run
  ring

theorem extends_right (hy : 0 < y 1) (hp : 0 < p) (hm : 0 < m)
    (h : y ∈ (patch l r w m).below) : y ∈ (patch l (r+p) w m).below := by
  rw [mem_below] at h ⊢
  refine h.imp id fun h => ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  rw [run_shift]
  linarith only [mul_pos hm (mul_pos hp hy)]

theorem tip (hm : 0 < m) (hw : m*p = w)
    (h : y ∈ (patch l (r+p) w m).below) (hn : y ∉ (patch l r w m).below) :
    0 ≤ y 2 ∧ y 2 < w*y 1 ∧ |run r y| ≤ p*y 1 := by
  rw [mem_below] at h hn
  have ht : 0 ≤ y 2 := le_of_not_gt fun hh => hn (.inl hh)
  obtain ⟨hu,hl,hr⟩ := h.resolve_left ht.not_gt
  have hh : -m*run r y ≤ y 2 := le_of_not_gt fun h' => hn (.inr ⟨hu,hl,h'⟩)
  rw [run_shift] at hr
  rw [← hw] at hu ⊢
  refine ⟨ht,hu,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_left _ hm
    linarith only [hh,hu]
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end

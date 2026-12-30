module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Mark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only finitely many positions have to be read on any one grid.
Their common average has the same ordinary and conditional charges
as soon as those charges are invariant at the sample positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

theorem roll_inter (s : ℝ) (E F : Set ℂ) :
    roll s (E ∩ F) = roll s E ∩ roll s F := preimage_inter

theorem roll_union (s : ℝ) (E F : Set ℂ) :
    roll s (E ∪ F) = roll s E ∪ roll s F := preimage_union

theorem roll_closure (s : ℝ) (E : Set ℂ) : roll s (closure E) = closure (roll s E) :=
  (rotation (Circle.exp (-s))).toHomeomorph.preimage_closure E

theorem roll_difference (s : ℝ) (E F : Set ℂ) :
    roll s (E \ closure F) = roll s E \ closure (roll s F) := by
  rw [← roll_closure]
  exact preimage_sdiff _ _ _

theorem roll_ball (s R : ℝ) : roll s (ball 0 R) = ball 0 R := by
  ext z
  simp only [roll,mem_preimage,mem_ball_zero_iff,LinearIsometryEquiv.norm_map]

theorem roll_shell (s κ : ℝ) : roll s (Cell.shell κ) = Cell.shell κ := by
  rw [Cell.shell,roll_difference,hull,core,roll_ball,roll_ball]

theorem roll_open (s : ℝ) (he : IsOpen E) : IsOpen (roll s E) :=
  he.preimage (rotation (Circle.exp (-s))).continuous

theorem roll_bounded (s : ℝ) (he : Bornology.IsBounded E) : Bornology.IsBounded (roll s E) :=
  (rotation (Circle.exp (-s))).isometry.antilipschitzWith.isBounded_preimage he

theorem roll_crossed (s : ℝ) (h : Crossed E F) : Crossed (roll s E) (roll s F) :=
  ⟨roll_open s h.first,roll_bounded s h.first_bounded,roll_open s h.last,
    roll_bounded s h.last_bounded,h.forth.rotate _,h.back.rotate _⟩

theorem roll_gap (s : ℝ) (h : Cell.gap E F a) : Cell.gap (roll s E) (roll s F) a := by
  intro z hz w hw
  rw [← roll_difference] at hz hw
  exact (h _ hz _ hw).trans_eq ((rotation (Circle.exp (-s))).dist_map ..)

private theorem divide (hn : 0 < n) (J : ℝ) :
    (∑ _i ∈ Finset.range (32*n), J) / (32*(n:ℝ)) = J := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem average_ball (hn : 0 < n) (f : Set ℂ → ℝ) (R : ℝ) :
    average n f (ball 0 R) = f (ball 0 R) := by
  simp only [average,roll_ball,divide hn]

theorem average_shell (hn : 0 < n) (f : Set ℂ → ℝ) (κ : ℝ) :
    average n f (Cell.shell κ) = f (Cell.shell κ) := by
  simp only [average,roll_shell,divide hn]

def corner (f : Set ℂ → ℝ) (E F : Set ℂ) :=
  f E + f F - f (E ∩ F) - f (E ∪ F)

def joint (f : Set ℂ → ℝ) (E F : Set ℂ) := f E + f F - f (E ∪ F)

theorem average_corner (hn : 0 < n) {J : ℝ}
    (h : ∀ i < 32*n, J = corner f (roll (angle n i) E) (roll (angle n i) F)) :
    J = corner (average n f) E F := by
  have he := Finset.sum_congr (rfl : Finset.range (32*n) = _) (fun i hi => h i (Finset.mem_range.mp hi))
  calc
    J = _ := (divide hn J).symm
    _ = _ := by
      rw [he]
      simp only [corner,average,roll_inter,roll_union,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      ring

theorem average_joint (hn : 0 < n) {J : ℝ}
    (h : ∀ i < 32*n, J = joint f (roll (angle n i) E) (roll (angle n i) F)) :
    J = joint (average n f) E F := by
  have he := Finset.sum_congr (rfl : Finset.range (32*n) = _) (fun i hi => h i (Finset.mem_range.mp hi))
  calc
    J = _ := (divide hn J).symm
    _ = _ := by
      rw [he]
      simp only [joint,average,roll_union,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

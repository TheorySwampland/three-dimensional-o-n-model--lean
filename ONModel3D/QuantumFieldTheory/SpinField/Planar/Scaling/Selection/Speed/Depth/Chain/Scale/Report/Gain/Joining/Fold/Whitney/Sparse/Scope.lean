module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Space

/-! Use a common enlarged integer depth for all sensing budgets and both signed expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Trace (Path)
open Magnetic.Word.Survey (Sensed)
open Magnetic.Word.Cluster (rings)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {m B j n : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {i : ℤ}

open Meet (PositiveScale window depth)
open Real (exp)

def horizon (B : ℕ) := 2*(B+1)

theorem horizon_pos (B : ℕ) : 1 ≤ horizon B := by unfold horizon; omega

theorem scope {l : Filter ℕ} {w : ℕ → ℝ} (hw : PositiveScale l w) (B : ℕ) :
    ∀ᶠ s in l, depth w B s ≤ depth (rootScale w) (horizon B) s := by
  filter_upwards [overlap hw,hw.large] with s hs h
  refine Nat.ceil_mono ((mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg B)).trans ?_)
  unfold horizon
  push_cast
  rw [← mul_assoc,mul_comm (B:ℝ) 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le_two)
    (by linarith only [h,hs.2])

theorem coverage {w : ℕ → ℝ} {s : ℕ} {C q : ℕ}
    (h : Covers K q C j) (hs : depth w B s ≤ j)
    (hi : (i.natAbs:ℝ) ≤ B*Meet.window w s)
    (hS : S ⊆ box ⌈exp (B*Meet.window w s)⌉₊)
    (F : (↥S → A) → I → ℝ) (hn : n ≤ depth w B s)
    (hf : Survey.Sensed K (depth w B s ^ q) n F) :
    ∃ t ≤ j^C, ∃ P : Kernel (↥S → A) I, P.mass = F ∧ Trace.Path K C j t i P := by
  have he := (Meet.lower_depth w B s).trans (Nat.cast_le.mpr hs)
  exact h i (Nat.cast_le.mp (hi.trans he)) S
    (hS.trans (Critical.Cut.box_subset (Nat.ceil_mono (Real.exp_le_exp.mpr he)))) F n
    (hn.trans hs) _ (Nat.pow_le_pow_left hs q) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end

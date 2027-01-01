module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One late depth supplies both conditional transfer and unconditional fidelity on the same box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {J : ℕ → ℕ} {m : ℕ}
    {K : Channel (width m) A} {α : ℝ}

theorem window (h : Production l J K U) (N k : ℕ)
    (ha : 0 < α) (hd : 0 < δ) (hu : δ ≤ 1/2) (c : ℝ) :
    ∃ j₀, ∀ᶠ s in l, ∀ j ∈ Icc j₀ (J s), ∀ h : Baseline U s (-(j:ℤ)),
      ∀ x : X, ‖x‖ ≤ 1 →
      let Q := table h (box (Survey.extentBox m j)) x
      let B := Layout.budget m N
      let r := Arm.test α k j
      Transferable K B j k r δ (exp (-c*j)) Q ∧ StableLaw K B j k r δ (exp (-c*j)) Q := by
  let B := Layout.budget m N
  refine later_iff.mp ?_
  filter_upwards [h.transferable B k ha hd hu c,h.stable B k ha hd c,
    late_high.eventually (eventually_ge_atTop 1)] with a ht hs hj hb x hx
  refine ⟨ht hb x hx _,hs hb x hx _ ?_⟩
  exact Critical.Cut.box_subset (Nat.cast_le (α := ℝ) |>.mp ((Layout.extent_le m N hj).trans (Nat.le_ceil _)))

theorem save {c c' : ℝ} (hc : c' < c) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, D * exp (-c*j) ≤ exp (-c'*j) := by
  filter_upwards [(tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hc))).eventually_ge_atTop D] with j hj
  refine (mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq ?_
  rw [Function.comp_apply,← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end

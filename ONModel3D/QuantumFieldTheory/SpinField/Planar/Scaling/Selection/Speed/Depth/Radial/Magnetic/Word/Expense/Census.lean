module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer

/-! All moment orders used by the terminal experiments share the same valid depth interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1000000

open Critical Filter Finset Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Sensed)
open Layout (budget)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k p : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {N : ℕ → ℕ} {x : X} {ε Z : ℝ}
local notation "B" => budget m 1
local notation "S" => box (extentBox m j)

def Census (K : Channel (width m) A) (U : ℤ → Expansion ℕ A X)
    (s j k p : ℕ) (x : X) (Z : ℝ) :=
  ∀ a ≤ 2*p+1, ∀ T ⊆ box (Probe.size B j), ∀ {I : Type} [Fintype I],
    ∀ F : (↥T → A) → I → ℝ, Sensed K (j^B) j F →
      Survey.sparseCost F U s (-(j:ℤ)) x k a ≤ Z

theorem census (h : Survey.Sparse l N K U) (k p : ℕ) (he : 0 < ε) :
    ∀ᶠ a in late l N, ∀ x, ‖x‖ ≤ 1 → Census K U a.1 a.2 k p x (Real.exp (ε*a.2)) := by
  filter_upwards [(eventually_all_finset (range (2*p+2))).mpr
    (fun a _ => later_iff.mpr (h k a B ε he))] with u hu x hx a ha T ht I _ F hf
  exact hu a (mem_range.mpr (by omega)) x hx T ht F u.2
    (Nat.le_mul_of_pos_left _ (by unfold budget; omega)) hf

theorem Census.price (h : Census K U s j k p x Z) (h₀ : Baseline U s (-(j:ℤ)))
    (hj : 1 ≤ j) (P : Kernel (↥(box (extentBox m j)) → A) I)
    (hp : Sensed K (j^B) j P.prob) {a : ℕ} (ha : a ≤ 2*p+1) :
    (table h₀ S x).price P k a ≤ Z := by
  rw [table_price]
  exact h a ha S (Layout.window_le m 1 hj) _ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end

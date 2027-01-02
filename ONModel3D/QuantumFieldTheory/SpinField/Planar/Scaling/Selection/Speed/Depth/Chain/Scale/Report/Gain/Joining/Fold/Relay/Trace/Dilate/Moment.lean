module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Internal

/-! Preserve the broad and sparse moment bounds and the internal symmetry at the original layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Fold.Lag.Endcap.Domain (budget)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B c j k : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}

open Recovery.Letter.Restart.Symmetry (Group3)

theorem broad (h : Survey.Broad l T U) (hc : 1 ≤ c) :
    Survey.Broad l (depth c T) (U ∘ layer c) := by
  intro k p B
  obtain ⟨C,hC,hh⟩ := h k p (budget B (2*c))
  refine ⟨C,hC,later_iff.mp ?_⟩
  filter_upwards [(lower hc).eventually (later_iff.mpr hh),late_high.eventually (level hc)]
    with z hs hj x hx S hS I _ F hf
  change Survey.sparseCost F U z.1 (layer c (-(z.2:ℤ))) x k p ≤ _
  rw [at_layer]
  exact (hs x hx S (hS.trans (hj.window B)) F hf).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self ..)) hC.le))

theorem sparse (h : Survey.Sparse l T K U) (hc : 1 ≤ c) :
    Survey.Sparse l (depth c T) K (U ∘ layer c) := by
  intro k p B ε hε
  refine later_iff.mp ?_
  filter_upwards [(lower hc).eventually (later_iff.mpr (h k p (budget B (2*c)) ε hε)),
    late_high.eventually (level hc)] with z hs hj x hx S hS I _ F n hn hf
  change Survey.sparseCost F U z.1 (layer c (-(z.2:ℤ))) x k p ≤ _
  rw [at_layer]
  exact (hs x hx S (hS.trans (hj.window B)) F n (hn.trans (hj.scale B))
    (hf.widen (hj.count B))).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self ..)) hε.le))

omit [Fintype A] in
theorem internal {β : Group3 →* Equiv.Perm A} (h : Expense.Internal l T β U) (hc : 1 ≤ c) :
    Expense.Internal l (depth c T) β (U ∘ layer c) := by
  intro k B
  refine later_iff.mp ?_
  filter_upwards [(lower hc).eventually (later_iff.mpr (h k (budget B (2*c)))),
    late_high.eventually (level hc)] with z hs hj S hS a ha v x hx
  simp only [Function.comp_apply,at_layer]
  exact hs S (hS.trans (hj.window B)) a ha v x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end

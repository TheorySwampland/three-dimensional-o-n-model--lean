module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Price

/-! Translation estimates on the enlarged domain still use the true physical layer of the original table. -/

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

theorem shifted (h : Exchange.Shifted l T U) (hc : 1 ≤ c) :
    Exchange.Shifted l (depth c T) (U ∘ layer c) := by
  intro k B M
  let R := ⌈M⌉₊
  filter_upwards [(lower hc).eventually (h k (budget B (2*c)) (R*(2*c):ℕ)),
    late_high.eventually (level hc)] with z hs hj x hx S hS a ha f hf
  change testNorm k 1 (Profile.test U z.1 (layer c (-(z.2:ℤ))) f x -
    Profile.test U z.1 (layer c (-(z.2:ℤ))) _ x) ≤ _
  rw [at_layer]
  refine (hs x hx S (hS.trans (hj.window B)) a (ha.trans (hj.extent B)) f hf).trans
    ((hj.error R).trans ?_)
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil M) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end

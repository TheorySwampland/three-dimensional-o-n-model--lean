module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two contrast estimates suffice for the signed row at a true
step. The second moment pays its ordinary cost. A higher moment is
used only on the smaller panel to pay the bounded-test bias. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {p q : Letters A} {n s a : ℕ} {y : ℝ}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}

structure Contrast (_hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (a : ℕ) (y : ℝ) : Prop where
  low : ∃ b : ℕ, b+1 ≤ a ∧ ∀ i,
    (((Actual.Test.sample q hq).tower p cubes).law (i+1)).moment 2 ≤ ((1+(i:ℝ))^b*1)^2
  high : ∃ k b : ℕ, ∃ D ≥ (0:ℝ), b*k+1 ≤ a ∧ 4*3^k*D^k ≤ y ∧ ∀ i,
    (((Actual.Test.sample q hq).tower p cubes).law (i+1)).moment k ≤ ((1+(i:ℝ))^b*D)^k

theorem Contrast.near (h : Contrast hp hq a y) (s : ℕ) :
    Near hp (actual p hq s) a y := by
  obtain ⟨k,b,D,hD,ha,he,hh⟩ := h.high
  exact (bias hp hq hD hh s).mono ha (by positivity) he

theorem Contrast.price (h : Contrast hp hq a y) (s : ℕ) :
    Reverse.Cost q 2 a 6 (Ray.clipped p q hq s) := by
  obtain ⟨b,hb,hh⟩ := h.low
  exact (Reverse.correction_cost (Actual.Test.sample q hq) (Actual.Test.control hq p (fun _ => 0))
    zero_le_one hh s).mono (by positivity) le_rfl hb (by norm_num)

theorem Contrast.one (h : Contrast hp hq a y) (s : ℕ) :
    actual p hq s 1 = 1 := by
  rw [actual,LinearMap.add_apply,(h.price s).zero,add_zero,average_apply]
  exact UniqueCFT.Report.Law.mean_const _ 1

theorem Contrast.priced (h : Contrast hp hq a y) (s : ℕ) :
    Dual.Priced q 2 a 7 (actual p hq s) := by
  intro n hn f
  have h₁ := raise (Power.average_priced hq s two_pos) zero_le_one le_rfl
    (Nat.zero_le a) le_rfl n hn f
  rw [actual,LinearMap.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add h₁ ((h.price s).bound n hn f)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end

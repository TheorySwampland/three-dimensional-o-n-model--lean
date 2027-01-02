module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping a perturbation at the common scale spends one extra moment for each requested power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_error cut_bound)
open Reverse (Test)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {y : ℝ} {f : Test A n}

theorem trim {X : Type} [Fintype X] {p : Law X} {F : X → ℝ}
    (hy : 0 < y) (hu : y ≤ 1)
    (h : Moment p ((d+1)*k) (y^2) F) :
    Moment p k (y^d) (F - cut y ∘ F) := by
  refine ⟨by positivity,?_⟩
  have he (x : X) : |(F-cut y ∘ F) x|^k ≤ (y^(d*k))⁻¹ * |F x|^((d+1)*k) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (cut_error hy (F x) d) k).trans_eq ?_
    rw [div_pow,← pow_mul,← pow_mul,div_eq_inv_mul]
  refine (p.mean_mono he).trans ?_
  rw [p.mean_const_mul,inv_mul_le_iff₀ (by positivity),← pow_mul,← pow_add]
  refine h.bound.trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hy.le hu (by ring_nf; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end

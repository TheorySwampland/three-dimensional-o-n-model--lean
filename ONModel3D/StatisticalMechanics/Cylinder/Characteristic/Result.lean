module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Limit
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Law
public import ONModel3D.StatisticalMechanics.Cylinder.Mixture.Result
import Mathlib.Tactic

/-! It suffices to compute all real linear characteristic functions of the oriented prism readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

theorem measurable_sample (N L : ℕ+) (n r : ℕ) [NeZero n] :
    Measurable (Mixture.sample (N := N) (L := L) (n := n) r) :=
  (Mixture.preserving N L 0).measurable.comp
    (((Periodic.continuous_read N L n (Affinity.half L r)).measurable.comp measurable_fst).prodMk
      measurable_snd)

theorem finiteLaw {β A : ℝ} {M : ℕ} [NeZero M] (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (h : Limit N β ρ A r R M) : Mixture.FiniteLaw N β ρ A r R M := by
  have : Shape.widths.IsCountablyGenerated := by unfold Shape.widths; infer_instance
  intro S f
  exact readings hρ hr hR (fun L : ℕ+ => Mixture.prism N L β (M*L.val))
    (fun _ p => Reading.Z S A (Mixture.sample r p))
    (fun L => (Reading.measurable_Z N L S A).comp (measurable_sample N L _ _))
    (h S) f

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Cube
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! Every fixed finite support eventually fits in the comparison region. The scalar error left after one quarter of the stopping depth vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Finset Filter
open scoped Classical Topology
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Experiment (reach)
open Recovery.Layer.Band.Tree (width_combine)
variable {m N : ℕ} {H r u δ : ℝ}

theorem cone_eventually (g : Register.Geometry m H r u δ) (X : Finset Site) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ X, x ∈ cone m N 0 j := by
  have hb : 1 < (width m:ℝ) := by linarith only [g.broad]
  have hd : Tendsto (fun N : ℕ => N/2) atTop atTop :=
    tendsto_atTop.2 fun p => (eventually_ge_atTop (2*p)).mono fun _ h => by omega
  refine (eventually_all_finset _).mpr fun x _ => ?_
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hb).comp hd).eventually_ge_atTop
    ((width m:ℝ)^j*‖x‖)] with N hn
  simp only [cone,Set.mem_ofPred_eq,Nat.cast_zero,zero_add,mul_one]
  exact hn.trans (le_mul_of_one_le_left (pow_nonneg (zero_lt_one.trans hb).le _) one_le_two)

theorem quarter_limit (C : ℝ) :
    Tendsto (fun N : ℕ => C / (2:ℝ)^(N/4)) atTop (𝓝 0) := by
  have hd : Tendsto (fun N : ℕ => N/4) atTop atTop :=
    tendsto_atTop.2 fun p => (eventually_ge_atTop (4*p)).mono fun _ h => by omega
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end

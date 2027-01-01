module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exhaust

/-! Every fixed layer exhausts the lattice as the stopping level grows, even if the top cube has a single site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Filter StatisticalMechanics
open Acceleration Turn
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Experiment (reach reach_enlarges)
open scoped Classical

variable {m N i k : ℕ} {H : ℝ} {X Y U V : Finset Site}

theorem boxes_deep {ι : Type} {f : Filter ι} {n : ι → ℕ} (K : ι → ℕ)
    (hm : 2 ≤ (Block.width m : ℝ)) (hn : Tendsto n f atTop) (i : ℕ) :
    Tendsto (fun j => boxes m (n j) (K j) i) f atTop := by
  have h₁ : 1 ≤ m := by
    have hw : 2 ≤ Block.width m := by exact_mod_cast hm
    unfold Block.width at hw
    omega
  have hu (b k : ℕ) : b ≤ Experiment.reach m b k := by
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      rw [Experiment.Layout.reach_succ,Recovery.Layer.Band.Tree.combine]
      exact Nat.add_le_add (ih.trans (Nat.le_mul_of_pos_right _ (Block.width_pos m))) h₁
  have hd : Tendsto (fun j => Experiment.reach m (n j-i) (K j)) f atTop :=
    tendsto_atTop_mono (fun _ => hu ..) ((tendsto_sub_atTop_nat i).comp hn)
  exact tendsto_atTop.mpr fun Y => hd.eventually (eventually_subset_box Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end

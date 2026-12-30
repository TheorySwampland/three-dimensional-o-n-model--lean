module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Symmetry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Exchange two endpoint words by grouping their finite readings.
This also identifies a single central leg with the first slot
of the outer word. No separation is needed for reindexing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}

theorem kernel_same (P : Fin q → Label s) (O : Fin p → Label s) (x : Cloud q) (y : Cloud p)
    (he : ∀ n, joint a M (batch P n) (sites (snap m n x)) =
      joint a M (batch O n) (sites (snap m n y))) :
    kernel a M P (region x) = kernel a M O (region y) := by
  have hl (L : Dual ℝ B) : Smooth.Grid.limit (width m) (Smooth.gridRead a M L P) [] (region x) =
      Smooth.Grid.limit (width m) (Smooth.gridRead a M L O) [] (region y) := by
    unfold Smooth.Grid.limit
    apply congrArg (limUnder atTop)
    funext n
    simp only [Smooth.Grid.sample,Smooth.Grid.normalized,Smooth.Grid.strideDiff,
      List.length_nil,pow_zero,one_smul]
    exact congrArg L (he n)
  simp only [kernel,hl]

theorem kernel_reindex (P : Fin q → Label s) (x : Cloud q) (σ : Equiv.Perm (Fin q)) :
    kernel a M (P ∘ σ) (region (x ∘ σ)) = kernel a M P (region x) := by
  have hl (L : Dual ℝ B) : Smooth.Grid.limit (width m) (Smooth.gridRead a M L (P ∘ σ)) []
      (region (x ∘ σ)) = Smooth.Grid.limit (width m) (Smooth.gridRead a M L P) [] (region x) := by
    unfold Smooth.Grid.limit
    apply congrArg (limUnder atTop)
    funext n
    simp only [Smooth.Grid.sample,Smooth.Grid.normalized,Smooth.Grid.strideDiff,
      List.length_nil,pow_zero,one_smul]
    exact Smooth.gridRead_permute a M L P σ n (snap m n x)
  simp only [kernel,hl]

private theorem slot_zero (x : Test) (g : Fin p → Test) (y : Fin p → Site) :
    joint a M (Fin.cons x g : Fin (p+1) → Test) (Fin.cons 0 y) =
      a.eval M (reading s.dynamics.Q (blend x (groupedSeries s (indices p) g y))) := by
  rw [joint,Product.observation,Smooth.indices_succ,Product.groupedSeries_cons,Product.grouped_map]
  have h₀ : linear (S 0) x = x := by
    rw [Meet.Restart.Layer.shiftMap_zero]
    exact Series.ext fun _ => rfl
  simp only [Fin.cons_zero,Function.comp_def,Fin.cons_succ,h₀]

private theorem batch_append (P : Fin q → Label s) (O : Fin p → Label s) (n : ℕ) :
    batch (Fin.append P O) n = Fin.append (batch P n) (batch O n) := by
  funext i
  cases i using Fin.addCases
  · simp only [batch,Fin.append_left]
  · simp only [batch,Fin.append_right]

theorem direct_comm (P : Fin q → Label s) (O : Fin p → Label s) (x : Cloud q) (y : Cloud p) :
    direct a M P O x y = direct a M O P y x := by
  refine kernel_same a M _ _ _ _ fun n => ?_
  rw [snap_append,batch_append,joint_group,slot_zero,snap_append,batch_append,joint_group,
    slot_zero,LocalTest.blend_comm]

theorem central (W : Label s) (O : Fin p → Label s) (y : Cloud p) :
    direct a M (fun _ : Fin 1 => W) O 0 y =
      kernel a M (Fin.cons W O : Fin (p+1) → Label s) (region (origin y)) := by
  refine kernel_same a M _ _ _ _ fun n => ?_
  rw [snap_append,batch_append,joint_group,snap_origin]
  have hs : sites (snap m n (0 : Cloud 1)) 0 = 0 := by
    funext j
    simp [sites,snap,Smooth.Grid.snap,region]
  have hx : groupedSeries s (indices 1) (batch (fun _ => W) n) (sites (snap m n 0)) = W.input n := by
    rw [show indices 1 = [0] by rfl,Product.groupedSeries_cons,hs,Meet.Restart.Layer.shiftMap_zero]
    have h₀ : linear (1 : Module.End ℝ (regular v.fixed)) (W.input n) = W.input n :=
      Series.ext fun _ => rfl
    rw [show batch (fun _ : Fin 1 => W) n 0 = W.input n from rfl,h₀]
    exact LocalTest.blend_unit _ v.estimates
  rw [hx]
  have hg : batch (Fin.cons W O : Fin (p+1) → Label s) n =
      Fin.cons (W.input n) (batch O n) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end

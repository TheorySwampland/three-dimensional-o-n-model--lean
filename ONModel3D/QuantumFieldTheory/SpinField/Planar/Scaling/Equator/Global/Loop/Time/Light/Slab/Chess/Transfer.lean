module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Stack
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer

/-! # Trace powers of local spacetime markings in the actual XY transfer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable (n : ℕ) (b d : ℕ+)

def transfer : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℝ :=
  Kernel.transfer betaChi (Angular.canonical n) (· + (1,0)) (· + (0,1))

theorem transfer_pos : (transfer n b d).PosSemidef :=
  Kernel.transfer_posSemidef betaChi_pos.le _ _ _

def reindex (L : ℕ+) :
    (ZMod L.val → Flat.Layer n b d) ≃ Field (SpinRow n L) b.val d.val :=
  (Equiv.curry _ _ _).symm.trans (repack n L b d)

theorem reindex_path (L : ℕ+) (x : ZMod L.val → Flat.Layer n b d) :
    (spatial n L).path (reindex n b d L x) = ∏ t, transfer n b d (x t) (x (t+1)) := by
  let e := Equiv.curry (ZMod L.val) (Flat.Section b d) (Angular.Bits n)
  change (spatial n L).path (repack n L b d (e.symm x)) = _
  rw [path_repack, Slab.Torus.weightWith, Flat.bonds, Fintype.card_congr e,
    transfer,Cycle.transfer_path]
  rfl

variable {n : ℕ} {h k l m p : ℕ} [NeZero m] [NeZero p]

def operator (F : Mark (Fin (h+1) → Angular.Bits n) k l m p) :=
  (column (transfer_pos n (period m k) (period p l)) h).matrix (inspect F)

theorem trace_stacked (a : ℕ) [NeZero a]
    (F : Mark (Fin (h+1) → Angular.Bits n) k l m p) :
    (((operator F)ᴴ * operator F)^a).trace =
      (spatial n (period (2*a) h)).total (stackAll a F) := by
  let L := period (2*a) h
  let b := period m k
  let d := period p l
  let f : (Fin (h+1) → Flat.Layer n b d) → ℂ := inspect F
  refine ((column (transfer_pos n b d) h).partition_tile a f).symm.trans ?_
  rw [column_partition]
  erw [Model.total]
  refine Fintype.sum_equiv (reindex n b d L) _ _ fun x => ?_
  erw [reindex_path n b d L x, Complex.ofReal_prod]
  have he := read_stack a F x
  simp only [Chain.tile,Chain.mirror,column_reverse,ite_apply]
  exact congrArg (fun z : ℂ =>
    (∏ t, (transfer n b d (x t) (x (t+1)) : ℂ)) * z) he.symm

theorem trace_blank (a : ℕ) [NeZero a] :
    (Flat.layer n (period m k) (period p l) ^ (2*(h+1)*a)).trace =
      (spatial n (period (2*a) h)).total
        (1 : Mark (SpinRow n (period (2*a) h)) k l m p) := by
  rw [Model.total_one, show 2*(h+1)*a = (period (2*a) h).val from Nat.mul_right_comm 2 _ _,
    Flat.trace_layer]
  exact (sum_path_one n _ (period m k) (period p l)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end

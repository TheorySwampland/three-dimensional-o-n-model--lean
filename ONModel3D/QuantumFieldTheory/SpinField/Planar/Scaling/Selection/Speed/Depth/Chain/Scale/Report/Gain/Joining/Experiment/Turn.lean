module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Action

/-! Remote cells may use different local frames. A permutation of the cells,
their daughters and the microscopic labels suffices for the initial marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian


open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Carrier.Spin (turn carryWord)
open LayerBridge.Exterior (read)

structure Turn (L : Layout m) (B : Type) where
  target : Equiv.Perm ↥L.leaf
  localMap : ↥L.leaf → Equiv.Perm ↥(box m)
  color : ↥L.leaf → ↥(box m) → Equiv.Perm B

namespace Turn

variable (a : Turn L B)

def move (z : ↥L.leaf) (w : Word B m) : Word B m :=
  fun d => a.color z ((a.localMap z).symm d) (w ((a.localMap z).symm d))

def pairs : Equiv.Perm (↥L.leaf × ↥(box m)) where
  toFun p := (a.target p.1,a.localMap p.1 p.2)
  invFun p := (a.target.symm p.1,(a.localMap (a.target.symm p.1)).symm p.2)
  left_inv := by rintro ⟨z,d⟩; simp
  right_inv := by rintro ⟨z,d⟩; simp

def index : Equiv.Perm L.Index := Equiv.sumCongr a.pairs (.refl _)

def forward (x : L.State B U) : L.State B U
  | .inl p => a.color (a.pairs.symm p).1 (a.pairs.symm p).2 (x (.inl (a.pairs.symm p)))
  | .inr z => x (.inr z)

def backward (x : L.State B U) : L.State B U
  | .inl p => (a.color p.1 p.2).symm (x (.inl (a.pairs p)))
  | .inr z => x (.inr z)

def perm : Equiv.Perm (L.State B U) where
  toFun := a.forward
  invFun := a.backward
  left_inv x := by
    funext j
    cases j with
    | inr => rfl
    | inl p =>
      change (a.color p.1 p.2).symm (a.color (a.pairs.symm (a.pairs p)).1
        (a.pairs.symm (a.pairs p)).2 (x (.inl (a.pairs.symm (a.pairs p))))) = x (.inl p)
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv x := by
    funext j
    cases j with
    | inr => rfl
    | inl p =>
      change a.color (a.pairs.symm p).1 (a.pairs.symm p).2
        ((a.color (a.pairs.symm p).1 (a.pairs.symm p).2).symm
          (x (.inl (a.pairs (a.pairs.symm p))))) = x (.inl p)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [Fintype B] [Fintype U] [Nonempty B] [Nonempty U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem perm_entry (x : L.State B U) (p : ↥L.leaf × ↥(box m)) :
    a.perm x (.inl (a.pairs p)) = a.color p.1 p.2 (x (.inl p)) := by
  change a.color (a.pairs.symm (a.pairs p)).1 (a.pairs.symm (a.pairs p)).2
    (x (.inl (a.pairs.symm (a.pairs p)))) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype B] [Fintype U] [Nonempty U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem input (x : L.State B U) (z : ↥L.leaf) :
    L.input (a.perm x) (a.target z).val = a.move z (L.input x z.val) := by
  rw [L.input_eq _ (a.target z).property,L.input_eq _ z.property]
  funext d
  obtain ⟨u,rfl⟩ := (a.localMap z).surjective d
  unfold move
  rw [Equiv.symm_apply_apply]
  exact a.perm_entry x (z,u)

end Turn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator

/-! The moving potentials are built from symmetric layers. Both the
central block and the extensive energy respect the cube and color
action, with their original finite cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update

open Finset Reference StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add digit)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord crop atSite move_inside child_room)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open scoped Classical

variable {A : Type} {β : Group3 →* Equiv.Perm A} {H : Layers A} {m r N s : ℕ}

def Invariant (β : Group3 →* Equiv.Perm A) (H : Layers A) :=
  ∀ r a x, H r (carryWord β a r x) = H r x

theorem carry_crop (β : Group3 →* Equiv.Perm A) (a : Group3) {v : ↥(box m)}
    (h : StatisticalMechanics.move v.val (box r) ⊆ box N)
    (h' : StatisticalMechanics.move (digit a.1 m v).val (box r) ⊆ box N) (x : Word A N) :
    crop h' (carryWord β a N x) = carryWord β a r (crop h x) := by
  funext i
  change β a (x ((digit a.1 N).symm (atSite h' i))) =
    β a (x (atSite h ((digit a.1 r).symm i)))
  refine congrArg (fun j => β a (x j)) ((digit a.1 N).injective ?_)
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change site a.1 v.val + i.val = site a.1 (v.val + ((digit a.1 r).symm i).val)
  rw [site_add]
  exact congrArg (site a.1 v.val + ·)
    (congrArg Subtype.val ((digit a.1 r).apply_symm_apply i)).symm

theorem Invariant.energy_carry (h : Invariant β H) (N : ℕ) (a : Group3) (x : Word A N) :
    energy H N (carryWord β a N x) = energy H N x := by
  unfold energy
  refine sum_congr rfl fun j _ => ?_
  symm
  refine Fintype.sum_equiv (digit a.1 (3*N/4)) _ _ fun v => ?_
  let hj := Nat.lt_succ_iff.mp (mem_range.mp j.property)
  have he := carry_crop β a (v := v) (energy_support hj v.property)
    (energy_support hj (digit a.1 (3*N/4) v).property) x
  exact (congrArg (H j.val) he |>.trans (h j.val a _)).symm

theorem Invariant.partial (h : Invariant β H) (s : ℕ) (a : Group3) (x : Word A s) :
    partialWord H s (carryWord β a s x) = partialWord H s x := by
  unfold partialWord
  refine sum_congr rfl fun j _ => ?_
  let hj := Critical.Cut.box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property))
  have he : Meet.Reading.project hj (carryWord β a s x) =
      carryWord β a j.val (Meet.Reading.project hj x) := rfl
  rw [he,h _ _ _]

theorem Invariant.central_carry (h : Invariant β H) (m s : ℕ) (a : Group3)
    (x : Word A (combine s m)) :
    central m s H (carryWord β a (combine s m) x) = central m s H x := by
  unfold central
  symm
  refine Fintype.sum_equiv (digit a.1 m) _ _ fun v => ?_
  have he := carry_crop β a (v := v) (move_inside v.property (child_room m s))
    (move_inside (digit a.1 m v).property (child_room m s)) x
  exact (congrArg (partialWord H s) he |>.trans (h.partial s a _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update
end

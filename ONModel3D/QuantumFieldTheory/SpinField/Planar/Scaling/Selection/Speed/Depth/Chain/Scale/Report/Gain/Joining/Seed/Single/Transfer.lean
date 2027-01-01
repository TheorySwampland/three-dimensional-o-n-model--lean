module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Promote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unpriced
import Mathlib.Tactic.Linarith

/-! Every original raw pin and every private input read by the
pixel mark lies in twice its radius in the enlarged coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Raw (Draw Weight Evidence)
open Recovery.Letter (Word)
open Joining.Experiment.Layout (coercePattern coerce_measurable)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {d : ℕ}

theorem spin_scale : loc m (Layout.radius m ℓ (k+1)) 0 = loc m ℓ (k+1) := rfl

set_option maxHeartbeats 700000 in
theorem spin_close {u : T₀} (hR : 2 ≤ R) {x : Site}
    (hx : x ∈ neighborhood (Shield.Lattice.patch L (w) (source u.val) R)) :
    dist (point (L₁) ℓ (k+1) (source (up u).val)) (loc m ℓ (k+1) x) ≤ 2*R := by
  have he := collar_dist (L := L) (ℓ := w) (i := source u.val) (R := R) (N := 0) (x := x) hx
  rw [Nat.eq_zero_of_le_zero u.property.1,size_self,spin_scale,mul_one] at he
  rw [same]
  linarith only [he,show (2:ℝ) ≤ R from by exact_mod_cast hR]

set_option maxHeartbeats 700000 in
theorem atom_close {u : T₀} {p : Pixel L}
    (hp : Sum.inl p ∈ forest L (source u.val) R) :
    dist (point (L₁) ℓ (k+1) (source (up u).val))
      (point (L₁) ℓ (k+1) (.inr (node k p))) ≤ R := by
  have he := group_dist (L := L) (N := 0) (ℓ := w) (i := source u.val) (j := .inl p) (R := R) (only_group (u := u) hp)
  rw [Nat.eq_zero_of_le_zero u.property.1,size_self,mul_one] at he
  rw [same]
  have hp' : point (L₁) ℓ (k+1) (.inr (node k p)) = point L (w) 0 (.inl p) := by
    change Lattice.axis (size m ℓ (k+1) (k+1)) (L.slot (.inl p)) =
      Lattice.axis (size m (w) 0 0) (L.slot (.inl p))
    rw [size_self,size_self]
  rw [hp']
  exact he

variable {b : U → B}

def shrink (L : Layout m) (k : ℕ) [Nonempty U] (b : U → B)
    (x : Draw (L.grow (k+1)).region ((L.grow (k+1)).State B U)) : Draw L.region (L.State B U) :=
  (coercePattern (L.region_eq _) x.1,(L.embedding k).project b x.2)

theorem coerce_apply {S T : Finset Site} (he : S = T) (x : Pattern 2 S)
    (j : ↥T) : coercePattern he x j = x ⟨j.val,he.symm ▸ j.property⟩ := by
  subst T
  rfl

variable [Nonempty U]
theorem at_node (x : (L₁).State B U) (p : Pixel L) :
    (L.embedding k).project b x (.inl p) = b (x (.inr (node k p))) := by
  change b ((L₁).atom k x ((L₁).down k p.1.val p.2)) = _
  rw [L.below (Nat.lt_succ_self k)]
  exact congrArg b ((L₁).atom_eq x (node k p).property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

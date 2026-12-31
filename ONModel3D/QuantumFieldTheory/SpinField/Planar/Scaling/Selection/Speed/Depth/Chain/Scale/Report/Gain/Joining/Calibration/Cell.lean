module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! A finite correction may read additional sites. Its channel uses
exactly the authorized inner box, irrespective of the old cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

open Finset Reference Carrier
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {A : Type} [Fintype A] {m r : ℕ} {β : Group3 →* Equiv.Perm A}

/-- Only letters in the enlarged active box may affect the correction. -/
def Inner (r : ℕ) (c : Word A m → A → ℝ) : Prop :=
  ∀ w v, (∀ x : ↥(box m), x.val ∈ box (m-r) → w x = v x) → ∀ a, c w a = c v a

def Equivariant (β : Group3 →* Equiv.Perm A) (c : Word A m → A → ℝ) : Prop :=
  ∀ g w a, c ((β g).symm ∘ w ∘ digit g.1 m) ((β g).symm a) = c w a

variable (T : Word A m → Law A)

def pad [Nonempty A] (r : ℕ) (w : Word A (m-r)) : Word A m :=
  fun x => if h : x.val ∈ box (m-r) then w ⟨x.val,h⟩ else Classical.arbitrary A

def realize [Nonempty A] (r : ℕ) : Channel (width m) A where
  cell := box (m-r)
  rule w := T (pad r w)

theorem interior [Nonempty A] (r : ℕ) : Meet.Mixing.Interior (realize T r) := by
  intro j hj k
  have hl := (box_mem_iff j (m-r)).mp (show j ∈ box (m-r) from hj) k
  have hu := abs_le.mpr hl
  have h : ((m-r:ℕ):ℤ) ≤ m := by exact_mod_cast Nat.sub_le m r
  simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem realize_rule [Nonempty A] (ht : Spin.Central m r (fun _ => T))
    (i : Site) (w : Word A m) : rule (interior T r) i w = T w := by
  refine ht i _ _ fun x hx => ?_
  change pad r (w ∘ Meet.Terminal.cell (interior T r)) x = w x
  rw [pad,dite_eq_left hx]
  rfl

theorem respects_of_rule {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (he : Equivariant β (fun w => (rule hc 0 w).mass)) : Tier.Respects β K := by
  intro g x i a
  let w : Word A m := fun j => x (width m • site g.1 i + j.val)
  have hl : K.input (Meet.Restart.Layer.relabel (site g.1) (β g) x) i =
      ((β g).symm ∘ w ∘ digit g.1 m) ∘ Meet.Terminal.cell hc := by
    funext d
    change (β g).symm (x (site g.1 (width m • i + d.val))) = _
    rw [site_add,Spin.site_smul']
    rfl
  rw [hl]
  exact he g w a

theorem equivariant_rule {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hK : Tier.Respects β K) : Equivariant β (fun w => (rule hc 0 w).mass) :=
  fun g w a => Letter.Packet.Field.Symmetry.Compatible.rule hc hK g 0 w a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
end

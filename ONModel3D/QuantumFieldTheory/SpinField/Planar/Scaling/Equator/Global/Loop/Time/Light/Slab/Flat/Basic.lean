module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Kernel.Positive
public import ONModel3D.StatisticalMechanics.Cylinder.High.Rotate
import Mathlib.Tactic.Ring

/-! # Finite-angle rectangular tori and rotation of all three periods -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)
open Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator


abbrev Section (b d : ℕ+) := ZMod b.val × ZMod d.val

def finite (β : ℝ) (n : ℕ) (L b d : ℕ+) := Angular.partition β (Cylinder.High.box L b d) n

def full (β : ℝ) (L b d : ℕ+) := torusPartition 2 β (Cylinder.High.box L b d)

variable (β : ℝ) (n : ℕ) (L b d : ℕ+)

theorem finite_pos : 0 < finite β n L b d := Angular.partition_pos β _ n

theorem full_pos : 0 < full β L b d := torusPartition_pos 2 β _

theorem finite_tendsto : Tendsto (fun n => finite β n L b d) atTop (𝓝 (full β L b d)) :=
  Angular.partition_tendsto β _

def transfer : Matrix (Section b d → Angular.Bits n) (Section b d → Angular.Bits n) ℂ :=
  Kernel.complexTransfer β (Angular.spin n) (· + (1,0)) (· + (0,1))

theorem transfer_pos {β : ℝ} (hβ : 0 ≤ β) : (transfer β n b d).PosSemidef :=
  Kernel.complexTransfer_posSemidef hβ _ _ _

theorem bonds (σ : Torus L b d → Spin 2) :
    torusWeight β (Cylinder.High.box L b d) σ =
      ∏ t : ZMod L.val, ∏ i : Section b d,
        Kernel.bond β (σ (t,i)) (σ (t,i+(1,0))) *
        Kernel.bond β (σ (t,i)) (σ (t,i+(0,1))) *
        Kernel.bond β (σ (t,i)) (σ (t+1,i)) := by
  have h₀ : Cylinder.High.box L b d (Pi.single 0 1) = (1,0,0) := by simp [Cylinder.High.box]
  have h₁ : Cylinder.High.box L b d (Pi.single 1 1) = (0,1,0) := by simp [Cylinder.High.box]
  have h₂ : Cylinder.High.box L b d (Pi.single 2 1) = (0,0,1) := by simp [Cylinder.High.box]
  simp only [Kernel.bond, ← Real.exp_add, ← Real.exp_sum, torusWeight, torusEnergy]
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun t _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Fin.sum_univ_three, h₀, h₁, h₂, Prod.mk_add_mk, add_zero, show i + (0,0) = i from add_zero i]
      ring

theorem value_rotate (u : Torus d L b → Angular.Bits n) :
    Angular.value β (Cylinder.High.box L b d) n (u ∘ Cylinder.High.rotate L b d) =
      Angular.value β (Cylinder.High.box d L b) n u := by
  have h := Cylinder.High.energy_rotate (L := L) (b := b) (d := d)
    β 0 (Angular.field n u)
  unfold Cylinder.High.energy Cylinder.High.field at h
  rw [Cylinder.High.spins_eq,Cylinder.High.spins_eq,zero_mul,zero_mul,add_zero,add_zero] at h
  exact congrArg Real.exp h

theorem partition_eq {T : Type} [Fintype T] [AddCommGroup T] [hT : DecidableEq T]
    (β : ℝ) (p : Site →+ T) (n : ℕ) :
    Angular.partition β p n = (Fintype.card (T → Angular.Bits n) : ℝ)⁻¹ *
      ∑ u, Angular.value β p n u := by
  have h : hT = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hT
  rfl

theorem finite_rotate : finite β n L b d = finite β n d L b := by
  let e := Equiv.arrowCongr (Cylinder.High.rotate L b d).symm (Equiv.refl (Angular.Bits n))
  rw [finite,finite,partition_eq,partition_eq,Fintype.card_congr e]
  exact congrArg (_ * ·) (Fintype.sum_equiv e _ _ fun u => (value_rotate β n L b d u).symm).symm

theorem full_rotate : full β L b d = full β d L b := by
  exact tendsto_nhds_unique (finite_tendsto β L b d)
    ((finite_tendsto β d L b).congr fun n => (finite_rotate β n L b d).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Flat
end

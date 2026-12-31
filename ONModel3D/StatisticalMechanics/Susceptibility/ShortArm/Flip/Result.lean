module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Resample.Bond
import Mathlib.Tactic

/-! An exterior component flip changes the joint density only through
the bonds crossing the cut. The empty-axis condition concerns the
external field and can be arranged by extracting its axial term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip

open FixedCenter.Large
open ExternalField (Profile action source)
open ExternalField.Decay (target)
open ShortArm.Flag (Bond axis bonds conn weight prob axis_of_mem)
open Cut (outer)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ U : Finset Site} {D : Finset Bond} {s : ↥Λ → ℤˣ}
    {w : Profile N}
open ShortArm.Cross (crossing)

theorem energy_split (β : ℝ) (a : Fin N) (hU : U ⊆ Λ) (σ : Pattern N Λ) :
    energy β Λ (axis a σ) =
      energy β U (axis a σ) + energy β (Λ \ U) (axis a σ) + crossing β a U σ := by
  simp only [energy,crossing,← mul_add,Finset.mul_sum (s := Directional.adjacent _ ∩ _)]
  exact congrArg (β * ·) (Resample.split_bonds hU (g := fun x y => axis a σ x * axis a σ y)
    (fun _ _ => mul_comm _ _))

theorem energy_inside (β : ℝ) (a : Fin N) (hU : U ⊆ Λ)
    (hs : ∀ x : ↥Λ, x.val ∈ U → s x = 1) (σ : Pattern N Λ) :
    energy β U (axis a (Sign.flip a s σ)) = energy β U (axis a σ) := by
  have he (x : Site) (hx : x ∈ U) : axis a (Sign.flip a s σ) x = axis a σ x := by
    rw [axis_of_mem _ _ (hU hx),axis_of_mem _ _ (hU hx),Sign.flip_hidden,
      hs ⟨x,hU hx⟩ hx,Sign.unit_one,one_mul]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun e h => ?_)
  obtain ⟨hx,hy⟩ := Flag.mem_bonds.mp h
  rw [he _ hx, he _ hy]

private theorem balance {p q x y A B C D : ℝ}
    (hp : p * Real.exp x = q * Real.exp y) (he : A - B = x - y + (C-D)) :
    p * Real.exp A = q * Real.exp B * Real.exp (C-D) := by
  have ha : A = x + (B-y) + (C-D) := by linarith only [he]
  rw [ha,Real.exp_add, Real.exp_add, ← mul_assoc, ← mul_assoc, hp,
    mul_assoc q, ← Real.exp_add, add_sub_cancel]

theorem free (β : ℝ) (a : Fin N) (hU : U ⊆ Λ) (hw : ∀ x, w x a = 0)
    (hs : ∀ x : ↥Λ, x.val ∈ U → s x = 1)
    (hd : ∀ x y : ↥Λ, x.val ∉ U → y.val ∉ U → conn D x.val y.val → s x = s y)
    (σ : Pattern N Λ) :
    Flag.weight β (outer Λ U) (axis a (Sign.flip a s σ)) D *
      Real.exp (action β Λ w 0 (Sign.flip a s σ)) =
    Flag.weight β (outer Λ U) (axis a σ) D * Real.exp (action β Λ w 0 σ) *
      Real.exp (crossing β a U (Sign.flip a s σ) - crossing β a U σ) := by
  refine balance (weight_energy β a hd σ) ?_
  rw [action_change β a hw, energy_split β a hU, energy_split β a hU σ, energy_inside β a hU hs]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flip
end

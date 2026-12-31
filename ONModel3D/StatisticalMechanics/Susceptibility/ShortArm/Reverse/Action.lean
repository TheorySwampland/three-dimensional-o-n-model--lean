module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip
import Mathlib.Tactic

/-! Reflecting the empty spin coordinate. The site field is unchanged,
so the ordinary action changes by a sum over the internal bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

open ExternalField (Profile)
open ExternalField.Decay (Internal tail head action_eq)
open FixedCenter.Large.Sign (flip flip_hidden flip_other unit unit_sq abs_unit)
open ShortArm.Flag (axis bonds Bond)
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {a : Fin N} {Λ : Finset Site} {w : Profile N}
  {K : Type} [Fintype K] {J : K → ↥Λ → ℝ}

def product (t : Site → ℝ) (e : Bond) : ℝ := t e.1 * t (ExternalField.Decay.target e)

theorem product_flip (a : Fin N) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ) (e : Internal Λ) :
    product (axis a (flip a ε σ)) e.val =
      unit (ε (tail e)) * unit (ε (head e)) * product (axis a σ) e.val := by
  have hi : e.val.1 ∈ Λ := (tail e).property
  have hj : ExternalField.Decay.target e.val ∈ Λ := (head e).property
  simp only [product,axis,dite_eq_left hi,dite_eq_left hj,flip_hidden,tail,head]
  ring

theorem product_same (a : Fin N) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ) (e : Internal Λ)
    (he : ε (tail e) = ε (head e)) :
    product (axis a (flip a ε σ)) e.val = product (axis a σ) e.val := by
  rw [product_flip,he,← sq,unit_sq,one_mul]

private theorem bond_change (a : Fin N) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ) (e : Internal Λ) :
    ⟪(flip a ε σ (tail e)).val,(flip a ε σ (head e)).val⟫_ℝ -
      ⟪(σ (tail e)).val,(σ (head e)).val⟫_ℝ =
        product (axis a (flip a ε σ)) e.val - product (axis a σ) e.val := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_sub_distrib,Finset.sum_eq_single a]
  · have hi : e.val.1 ∈ Λ := (tail e).property
    have hj : ExternalField.Decay.target e.val ∈ Λ := (head e).property
    simp only [Real.inner_apply,product,axis,dite_eq_left hi,dite_eq_left hj,tail,head]
  · intro j _ hj
    rw [flip_other ε σ _ hj,flip_other ε σ _ hj,sub_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem source_flip (hw : ∀ z, w z a = 0) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ) :
    ExternalField.source Λ w 0 (flip a ε σ) = ExternalField.source Λ w 0 σ := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = a
  · simp [hj,hw]
  rw [flip_other ε σ i hj]

theorem action_change (β : ℝ) (hw : ∀ z, w z a = 0) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ)
    (hu : Wire.extra a J (flip a ε σ) = Wire.extra a J σ) :
    Wire.action β a Λ w J (flip a ε σ) - Wire.action β a Λ w J σ =
      ∑ e ∈ bonds Λ, β * (product (axis a (flip a ε σ)) e - product (axis a σ) e) := by
  rw [Wire.action,Wire.action,hu,add_sub_add_right_eq_sub,action_eq]
  change exchange tail head (fun _ => β) (flip a ε σ) + ExternalField.source Λ w 0 (flip a ε σ) -
    (exchange tail head (fun _ => β) σ + ExternalField.source Λ w 0 σ) = _
  rw [source_flip hw,add_sub_add_right_eq_sub,exchange,exchange,← Finset.sum_sub_distrib,
    ← Finset.sum_coe_sort (bonds Λ)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub,bond_change]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse
end

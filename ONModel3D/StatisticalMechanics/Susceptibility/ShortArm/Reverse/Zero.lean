module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Action
import Mathlib.Tactic

/-! The homogeneous flip preserves the free wiring factors even when
their coupling profiles have arbitrary signs. Hence a spin coordinate
omitted from every site field has zero mean. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

open MeasureTheory
open LeeYang (prior mean bias projection)
open ExternalField (Profile)
open FixedCenter.Large.Sign (flip flip_hidden unit integral_flip)

variable {N : ℕ+} {a : Fin N} {Λ : Finset Site} {w : Profile N} {β : ℝ}
    {K : Type} [Fintype K] {J : K → ↥Λ → ℝ}

theorem cancel {I : Type} [Fintype I] (a : Fin N) (ε : I → ℤˣ)
    {H F : (I → Spin N) → ℝ}
    (h : ∀ σ, F (flip a ε σ) * Real.exp (H (flip a ε σ)) = -(F σ * Real.exp (H σ))) :
    mean H F = 0 := by
  let G (σ : I → Spin N) := F σ * Real.exp (H σ)
  have he := integral_flip (a := a) ε G
  rw [show (fun σ => G (flip a ε σ)) = (fun σ => -G σ) from funext h,integral_neg] at he
  have hz : (∫ σ, G σ ∂prior I N) = 0 := by linarith only [he]
  exact (congrArg (· / LeeYang.partition H) hz).trans (zero_div _)

theorem mean_zero (he : ∀ z, w z a = 0) (x : ↥Λ) :
    mean (Wire.action β a Λ w J) (bias x a) = 0 := by
  let ε : ↥Λ → ℤˣ := fun _ => -1
  refine cancel a ε fun σ => ?_
  have hp (k : K) : projection (J k) a (flip a ε σ) = -projection (J k) a σ := by
    simp [projection,flip_hidden,ε,unit,Finset.sum_neg_distrib]
  have hu : Wire.extra a J (flip a ε σ) = Wire.extra a J σ := by
    simp only [Wire.extra,hp,Real.cosh_neg]
  have ha := action_change β he ε σ hu
  have hz := Finset.sum_eq_zero (s := Flag.bonds Λ) (f := fun e =>
      β * (product (Flag.axis a (flip a ε σ)) e - product (Flag.axis a σ) e))
    (fun e h => by rw [product_same a ε σ ⟨e,h⟩ rfl,sub_self,mul_zero])
  rw [sub_eq_zero.mp (ha.trans hz)]
  simp [bias,ε,unit]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

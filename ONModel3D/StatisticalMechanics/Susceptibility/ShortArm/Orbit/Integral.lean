module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit.Definition

/-! Symmetrize with respect to exterior components before resampling
the observation cube. The set of open bonds is fixed throughout. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open MeasureTheory FixedCenter.Large
open ShortArm.Flag (Bond)
open Cut (cube emb)

variable {N : ℕ+} {Λ U : Finset Site} {z : Site} {r : ℕ}

theorem integral_avg (a : Fin N) (U : Finset Site) (D : Finset Bond)
    {F : Pattern N Λ → ℝ} (hF : Continuous F) :
    (∫ σ : Pattern N Λ, avg (fun ε => F (Sign.flip a (turn U D ε) σ))
      ∂LeeYang.prior ↥Λ N) = ∫ σ, F σ ∂LeeYang.prior ↥Λ N := by
  simp only [avg,integral_const_mul]
  rw [integral_finsetSum (f := fun (ε : ↥Λ → ℤˣ) σ => F (Sign.flip a (turn U D ε) σ))
    _ fun ε _ => Sign.integrable_of_continuous (hF.comp (Sign.continuous_flip _))]
  simp only [Sign.integral_flip,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ Sign.card_pos.ne',one_mul]

theorem flip_in (a : Fin N) (D : Finset Bond) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ)
    {x : ↥Λ} (hx : x.val ∈ U) : Sign.flip a (turn U D ε) σ x = σ x := by
  refine Subtype.ext (PiLp.ext fun l => ?_)
  by_cases hl : l = a
  · subst l
    rw [Sign.flip_hidden,turn_in D ε hx,Sign.unit_one,one_mul]
  exact Sign.flip_other _ _ _ hl

theorem take_flip (a : Fin N) (hi : cube z r ⊆ Λ) (D : Finset Bond)
    (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ) :
    Cut.take hi (Sign.flip a (turn (cube z r) D ε) σ) = Cut.take hi σ :=
  funext fun x => flip_in a D ε σ (x := emb hi x) (Finset.mem_image_of_mem _ x.property)

theorem continuous_take (hi : cube z r ⊆ Λ) :
    Continuous (Cut.take (N := N) hi) :=
  continuous_pi fun x => continuous_apply (emb hi x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

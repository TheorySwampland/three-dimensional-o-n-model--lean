module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Static
import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current

/-! At fixed positive field the diagonal twist symbol is continuous at zero.
Its value there bounds the transverse second moment from above. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open Stiffness.Deficit (fieldPhase)
open Stiffness.Slab (fieldStiffness)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

/-- The current of a bond in any coordinate direction has summable correlations. -/
theorem summable_current (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (l : Fin 3) :
    Summable (Ward.pairing β (fieldPhase β i h) (basicRotation i j) (basicRotation i j) l l) := by
  have hs : Summable (Ward.pairing β (fieldPhase β i h) (basicRotation i j) (basicRotation i j)
      0 0) := Deficit.summable_fieldCorr hN hβ hh hij
  let π := Equiv.swap 0 l
  let e : Site ≃ Site := Equiv.arrowCongr π (Equiv.refl ℤ)
  refine (hs.comp_injective e.injective).congr fun x => ?_
  have ht := Isotropy.pairing_turn (β := β) (π := π) (ε := 1)
    (Susceptibility.Kernel.reflected hN hβ hh i) (basicRotation_skew i j)
    (fun _ => .inl rfl) 0 0 x
  have he : signedPermutation π 1 x = e x := by
    funext k
    change (1 : Fin 3 → ℤ) k * x (Equiv.swap 0 l k) = x ((Equiv.swap 0 l).symm k)
    simp
  rw [he,show π 0 = l from Equiv.swap_apply_left _ _,sub_self,add_zero] at ht
  simpa only [Function.comp_apply,Pi.one_apply,Int.cast_one,one_mul] using ht.symm

/-- The diagonal contact term minus the Fourier series of the matching current. -/
def curvature (β : ℝ) (i j : Fin N) (h : ℝ) (l : Fin 3) (k : Momentum) : ℂ :=
  (Ward.contact β (fieldPhase β i h) (basicRotation i j) (basicRotation i j) l : ℂ) -
    transform (Ward.pairing β (fieldPhase β i h) (basicRotation i j) (basicRotation i j) l l) k

theorem curvature_symbol (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (l : Fin 3) :
    HasSymbol (twist β (fieldPhase β i h) (basicRotation i j) (basicRotation i j) l l) 0
      (curvature β i j h l) := by
  have hs := (symbol_delta.const_mul
    (Ward.contact β (fieldPhase β i h) (basicRotation i j) (basicRotation i j) l)).add
      ((symbol (summable_current hN hij hβ hh l)).const_mul (-1))
  convert hs using 1
  · funext x
    rw [Ward.twist_eq]
    simp only [true_and,add_self_div_two]
    split_ifs <;> ring
  · funext k
    unfold curvature
    push_cast
    ring

theorem continuous_curvature (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (l : Fin 3) : Continuous (curvature β i j h l) :=
  continuous_const.sub (continuous_transform (summable_current hN hij hβ hh l))

theorem fieldStiffness_le_curvature (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    fieldStiffness β i j h ≤ (curvature β i j h 0 0).re := by
  rw [curvature,Complex.sub_re,Complex.ofReal_re,
    transform_zero (summable_current hN hij hβ hh 0)]
  refine (Deficit.fieldStiffness_le_static hN hβ hh hij).trans_eq ?_
  refine congrArg₂ (· - ·) ?_ rfl
  simp only [Ward.contact,Twist.inner_basicRotation hij,FixedCenter.Large.contact]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end

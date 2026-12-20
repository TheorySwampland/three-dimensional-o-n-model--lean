module

public import ONModel3D.StatisticalMechanics.Lateral.Step
public import ONModel3D.StatisticalMechanics.Lateral.Packing
import ONModel3D.StatisticalMechanics.Lateral.Rayleigh
import ONModel3D.StatisticalMechanics.Prism.Spectrum.Local
import Mathlib.Tactic.Ring

/-! The one-step estimate for a disjoint family of insertions,
ising-ii/lateral.md, lines 16–24, and os/vector/surface.md, lines 78–88.
The two layer weights surround the action on the interlayer kernel. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Prism Prism.Spectrum

variable {N : ℕ+} {B : Finset Site} {β : ℝ} {ι : Type*}

private theorem pairing_of_action (hβ : 0 ≤ β) (D : C(Pattern N B × Pattern N B,ℝ))
    (F G H : C(Pattern N B,ℝ))
    (he : ∀ x, (∫ y, kernel N B β x y * (D (x,y) * (G * endWeight N B β) y)
      ∂reference N B) = ∫ y, kernel N B β x y * H y ∂reference N B) :
    (spin N B hβ).pairing F (push (spin N B hβ) D G) =
      form β (F * endWeight N B β) H := by
  rw [form_eq, Transfer.pairing, spin_ρ]
  apply integral_congr_ae
  filter_upwards with x
  rw [← he x, push_apply, spin_ρ]
  simp only [← integral_const_mul, spin_T, ContinuousMap.mul_apply]
  apply integral_congr_ae
  filter_upwards with y
  ac_rfl

theorem packed_step (hβ : 0 ≤ β) (I : Finset ι) (u : ι → Block N B)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (u i).S (u j).S) :
    BoundedStep (spin N B hβ) (∏ i ∈ I, (u i).weight β) (∑ i ∈ I, (u i).cost β) := by
  intro F G
  let A := spin N B hβ
  let c := ∑ i ∈ I, (u i).cost β
  let b := endWeight N B β
  obtain ⟨H, hH, he⟩ := packed_action hβ I u hd (G * b)
  rw [pairing_of_action hβ _ F G H (by simpa only [ContinuousMap.prod_apply] using he)]
  have hp (f : C(Pattern N B,ℝ)) : 0 ≤ A.pairing f f :=
    integral_nonneg fun _ => mul_self_nonneg _
  have hr (f : C(Pattern N B,ℝ)) :
      form β (f * b) (f * b) ≤ Real.exp (speed A) * A.pairing f f := by
    rw [← spin_pairing hβ]
    exact rayleigh_le A (Real.exp_pos _) (partition_le_speed A) f
  have hc : 1 ≤ Real.exp c :=
    Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun i _ => (u i).cost_nonneg hβ)
  have hc' : Real.exp c ≤ Real.exp c ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (Real.exp_pos _).le hc
  have hu := hH.trans (mul_le_mul hc' (hr G) (form_nonneg hβ _) (sq_nonneg _))
  apply abs_le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
  refine ((form_sq_le hβ _ H).trans
    (mul_le_mul (hr F) hu (form_nonneg hβ _) (mul_nonneg (Real.exp_pos _).le (hp F)))).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (hp F), Real.sq_sqrt (hp G)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end

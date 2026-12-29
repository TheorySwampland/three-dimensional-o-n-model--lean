module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Shift
import Mathlib.Tactic.Positivity

/-! A bound for a time average includes the integrability of its
defining integral. The comparisons below are all at one center. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop

def Estimate (α t : ℝ) (F : ℝ → ℝ) (A : ℝ) : Prop :=
  Weighted α F t ∧ smooth α F t ≤ A

namespace Estimate

variable {α t A B c : ℝ} {F G : ℝ → ℝ}

theorem relax (h : Estimate α t F A) (he : A ≤ B) : Estimate α t F B :=
  ⟨h.1,h.2.trans he⟩

theorem add (h : Estimate α t F A) (k : Estimate α t G B) :
    Estimate α t (fun x => F x + G x) (A+B) :=
  Solo.Side.price_add h k

theorem mul (h : Estimate α t F A) (hc : 0 ≤ c) :
    Estimate α t (fun x => c * F x) (c*A) := Solo.Side.price_scale hc h

theorem constant (ha : 0 < α) (t c : ℝ) : Estimate α t (fun _ => c) c := by
  refine ⟨weighted_const ha c t,?_⟩
  rw [smooth,integral_mul_const,kernel_mass ha,one_mul]

theorem mono_ae (h : Estimate α t G B) (ha : 0 < α) (hm : Measurable F)
    (hp : ∀ x, 0 ≤ F x) (hle : ∀ᵐ v, F (t+v) ≤ G (t+v)) : Estimate α t F B := by
  have he := hle.mono fun v hv => mul_le_mul_of_nonneg_left hv (timeKernel_nonneg ha v)
  have hi : Weighted α F t :=
    Integrable.mono_nonneg h.1
      ((measurable_kernel α).mul (hm.comp (measurable_const.add measurable_id'))).aestronglyMeasurable
      (.of_forall fun v => mul_nonneg (timeKernel_nonneg ha v) (hp _)) he
  exact ⟨hi,(integral_mono_ae hi h.1 he).trans h.2⟩

theorem mono (h : Estimate α t G B) (ha : 0 < α) (hm : Measurable F)
    (hp : ∀ x, 0 ≤ F x) (hle : ∀ x, F x ≤ G x) : Estimate α t F B :=
  h.mono_ae ha hm hp (.of_forall fun _ => hle _)

theorem shifted (h : Estimate α t F A) (ha : 0 < α) (hm : Measurable F)
    (hp : ∀ x, 0 ≤ F x) {z L : ℝ} (hz : |z| ≤ L) :
    Estimate α t (fun x => F (x+z)) (exp (α*L)*A) := by
  have hh := (h.1.shift_le ha hm hp hz).trans (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le)
  simpa only [Estimate,Weighted,smooth,add_right_comm t z] using And.intro (h.1.shift ha hm z) hh

end Estimate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

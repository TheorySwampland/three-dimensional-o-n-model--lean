module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Pulse
import Mathlib.Tactic.Ring

/-! # The price of a magnetic site through the panel motion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Budget.Trial

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag} {X a C : ℝ}

theorem bound (hx : 0 < X) (hc : X ≤ C) (ha : 0 < a) (hμ : ResamplesWindow betaChi V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hA : ∀ j ∈ A, j.2.1 ⊆ W) :
    let G := fun x s => Pulse.price μ X V D.toLeft P (D.toRight ∪ (panel W a s).read.toRight) A x
    (∀ x ∈ W, IntegrableOn (G x) (Set.Icc (0:ℝ) 1)) ∧
      ∑ x ∈ W, (∫ s in Set.Icc (0:ℝ) 1, G x s) ≤
        12 * cmi (Shell.H μ X V) (truth P) D (truth W) * (C / a) := by
  intro G
  let I := cmi (Shell.H μ X V) (truth P) D (truth W)
  have hi : 0 ≤ I := (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hpw)
  have hk : 0 ≤ 2 * (X / a) * I := mul_nonneg (mul_nonneg zero_le_two (div_pos hx ha).le) hi
  have hm (z : Axis W) : Shell.Fisher.marker W z ≤ 1 := by
    simp [Shell.Fisher.marker]
  have hb := mask hx ha hμ hp hw hd hpw hA (Shell.Fisher.marker W) hm
  obtain ⟨hu,hv⟩ := Shell.Fisher.price_budget X hμ (true_subset hd) hp (white_subset hd)
    (fun j hj => (hA j hj).trans hw) hw (Subset.refl W) (color W) (fun _ _ => rfl)
    (speed W X a) (speed W X a) (fun s _ => (1+s)*a)
    (ae_of_all _ (curve_input X a W)) (ae_restrict_of_ae (distinct D.toRight W ha)) hk hb
  refine ⟨hu,hv.trans ?_⟩
  calc
    6 * (2 * (X / a) * I) = 12 * I * (X / a) := by ring
    _ ≤ 12 * I * (C / a) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc ha.le)
      (mul_nonneg (by norm_num) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end

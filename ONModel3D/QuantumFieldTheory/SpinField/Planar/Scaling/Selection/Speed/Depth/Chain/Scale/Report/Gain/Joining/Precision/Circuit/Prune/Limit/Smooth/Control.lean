module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Integrand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Nearest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar.Envelope
import Mathlib.Tactic.Ring

/-! A single integrable function of the external positions controls the
entire family of kernels in a neighborhood of the internal positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open MeasureTheory Filter
open QFTInfra.Foundation (Config)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining.Spherical.Pressure
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {n : ℕ} {b : Block} {K : Kernel 2}

theorem control (hK : Hard.Pointwise K) (hb : b.compact) (d : ℝ) (c : Fin n → Fin 2) :
    ∃ H : Config 2 b.n → ℝ, Integrable H ∧ ∀ x, Margin b x d →
      ∀ᵐ y, ‖integrand K b c x y‖ ≤ H y := by
  obtain ⟨B,hB,hp⟩ := hK _ (Fin.append c b.l)
  obtain ⟨C,hC,hm⟩ := mass_bound hb
  let T := (d ^ (-((5:ℝ)/4))) ^ (n+b.n)
  have hi := (Hard.integral_bound (by norm_num : (0:ℝ) ≤ 5/4) (by norm_num) b.n).1
  refine ⟨_,hi.const_mul (B*T*C),?_⟩
  intro x h
  have ht : 0 ≤ T := pow_nonneg (Real.rpow_nonneg h.positive.le _) _
  filter_upwards [ae_injective_config b.n] with y hy
  rw [integrand,Real.norm_eq_abs,abs_mul]
  by_cases hz : mass b.f y = 0
  · rw [hz,abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB ht) hC) (Hard.cover_nonneg _ _)
  have hs := mass_support (b := b) hz
  have h₁ := (hp _ (h.append hy hs)).trans
    (mul_le_mul_of_nonneg_left (h.majorant hs (by norm_num : (0:ℝ) ≤ 5/4) hy) hB)
  refine (mul_le_mul h₁ (hm y) (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq ?_
  unfold T Hard.cover
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end

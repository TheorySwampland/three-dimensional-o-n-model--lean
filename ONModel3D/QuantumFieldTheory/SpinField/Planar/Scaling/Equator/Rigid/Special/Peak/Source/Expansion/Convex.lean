module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every spin configuration the affine tilt is bounded by
one of the two endpoint weights. This gives a common mass bound
from just two partition function limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open scoped Topology

open Critical NonGaussian

variable {F : Frame} {B M t : ℝ} {f g : Point 2 → ℝ}

theorem mass_le (h : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (ht : |t| ≤ 1) :
    F.mass (affine f g t) ≤ F.mass (affine f g 1) + F.mass (affine f g (-1)) := by
  have hi (s : ℝ) := (Frame.covered_weight h (compact hf hg s)).integrable F.ν
  unfold Frame.mass
  rw [← integral_add (hi _) (hi _)]
  refine integral_mono (hi _) ((hi _).add (hi _)) fun σ => ?_
  simp only [weight h hf hg,one_mul,neg_one_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have he := (le_abs_self (t*F.field g σ)).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht : |t*F.field g σ| ≤ |F.field g σ|)
  refine (exp_le_exp.mpr he).trans ?_
  rcases le_total 0 (F.field g σ) with hp|hp
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hp]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem segment (hν : IsFreeBoundaryState betaChi F.ν) (h : 0 < F.ρ)
    (hf : ∀ t : ℝ, |t| ≤ 1 → PositiveSource (affine f g t) B)
    (hm : F.mass (affine f g 1) + F.mass (affine f g (-1)) ≤ M) :
    Segment F f g B M := by
  have h₀ : CompactSource f := by
    simpa [affine] using (hf 0 (by norm_num)).toCompactSource
  have h₁ : CompactSource g := by
    simpa [affine] using (hf 1 abs_one.le).toCompactSource.sub h₀
  exact ⟨hν,h,h₀,h₁,hf,fun _ ht => (mass_le h h₀ h₁ ht).trans hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end

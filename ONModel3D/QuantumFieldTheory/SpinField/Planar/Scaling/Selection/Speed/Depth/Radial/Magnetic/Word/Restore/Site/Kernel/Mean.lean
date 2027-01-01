module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Weight
import Mathlib.Tactic.Ring

/-! A uniform pointwise kernel estimate on these small supports controls the
actual product moment, without using the kernel on any collision set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry (interaction_radius radius_smul radius_pos)
open Critical.Interaction (Kernel UnitTwoPoint)
open Insertion.Radial (state Good inv_radius axisTime radius_axisTime)
open Chain.Scale.Report.Gain.Joining
open Spherical (Hall Data)
open Network.Diagram (radius_triangle radius_distance_comm)
open scoped RealInnerProductSpace Topology Classical

variable {μ : FieldLaw 2} {K : Kernel 2} {δ L : ℝ} {i : Fin 2}
    {x y : Point 2} {X Y : Config 2 1} (s : Data μ K δ)

open Recovery.Layer.Match
open Multiple.Expansion.Window (Valid placeTest placeTest_apply placeTest_support placeTest_compact window)
open Shear.Net.Window (mass)
variable {ψ φ : RealTest} {Q : FieldLaw 2} {r : Spacing}

open Spherical.Cell (spin)
open Finset
variable {n : ℕ} {d : Fin n → Fin 2} {r₀ : Fin n → Spacing}
    {x₀ : Config 2 n} {D : Fin n → ℝ} {Y₀ ε : ℝ}

def weightedKernel (K : Kernel 2) (δ : ℝ) (d : Fin n → Fin 2)
    (D : Fin n → ℝ) (X : Config 2 n) :=
  (∏ j, (D j)^δ) * K n d X

include s in
theorem smooth_moment (hψ : Pack.Probe Q ψ) (d : Fin n → Fin 2)
    (x : Config 2 n) (r : Fin n → Spacing) (hD : ∀ j, 0 < D j) :
    Integrable (fun X => weightedKernel K δ d D X * weights δ ψ x r X) ∧
    (∫ ω, ∏ j, smooth ψ δ (D j) (x j) (r j) (d j) ω ∂μ.toMeasure) =
      ∫ X, weightedKernel K δ d D X * weights δ ψ x r X := by
  let f := windows δ ψ x r
  let a := (∏ j, (D j)^δ) * ∏ j, coefficient δ ψ (r j)
  obtain ⟨hi,he⟩ := s.moments n d f (windows_compact hψ δ x r)
  have hh : (fun X => weightedKernel K δ d D X * weights δ ψ x r X) =
      fun X => a * (K n d X * ∏ j, f j (X j)) := by
    funext X
    unfold weightedKernel weights mass a f
    ring
  rw [hh]
  refine ⟨hi.const_mul a,?_⟩
  rw [integral_const_mul,← he,mixedMoment,← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  simp only [smooth_apply ψ δ _ _ (hD _),prod_mul_distrib,a,spin,f,windows]

include s in
theorem smooth_estimate (hψ : Pack.Probe Q ψ) (d : Fin n → Fin 2)
    (x : Config 2 n) (r : Fin n → Spacing) (hD : ∀ j, 0 < D j)
    (h : ∀ X : Config 2 n, (∀ j, radius (X j-x j) ≤ (r j).val) →
      |weightedKernel K δ d D X - Y₀| ≤ ε) :
    |(∫ ω, ∏ j, smooth ψ δ (D j) (x j) (r j) (d j) ω ∂μ.toMeasure) - Y₀| ≤ ε := by
  obtain ⟨hi,he⟩ := smooth_moment s hψ d x r hD
  have hw := weights_integrable hψ δ x r
  have hm (b : ℝ) : (∫ X, b * weights δ ψ x r X) = b := by
    rw [integral_const_mul,weights_total hψ,mul_one]
  rw [he,← hm Y₀,← integral_sub hi (hw.const_mul Y₀),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.const_mul ε) (.of_forall fun X => ?_)).trans_eq (hm ε)
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (weights_nonneg hψ δ x r X)]
  by_cases hz : weights δ ψ x r X = 0
  · simp only [hz,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (h X (weights_support hψ hz)) (weights_nonneg hψ δ x r X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end

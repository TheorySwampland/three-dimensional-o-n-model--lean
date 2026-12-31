module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Integral.Product
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-! The power from each transported spin test combines with the
Jacobian to give precisely the magnetic dimension of that leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set
open scoped Topology Classical

namespace Integral

variable {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}

variable {n : ℕ} {U : Fin n → Set (Point 2)}
  {φ : Fin n → Point 2 → Point 2} {r : Fin n → Point 2 → ℝ}
  (h : ∀ i, Valid (U i) (φ i) (r i))

variable {Δ : ℝ} {f g : Fin n → Point 2 → ℝ}
  (hu : ∀ i, MeasurableSet (U i)) (hf : ∀ i, Function.support (f i) ⊆ U i)
  (hg : ∀ i, Function.support (g i) ⊆ φ i '' U i)
  (he : ∀ i, ∀ x ∈ U i, g i (φ i x) = r i x ^ (Δ-3) * f i x)

private theorem restrict_source {F : Config n → ℝ} (hF : ∀ i, Function.support (f i) ⊆ U i)
    (w : Fin n → Point 2 → ℝ) {x : Config n} (hx : x ∉ region U) :
    F x * (∏ i, w i (x i) * f i (x i)) = 0 := by
  by_contra hn
  refine hx fun i => hF i ?_
  exact right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i
    (Finset.mem_univ i))

include h he in
theorem cancel (K : Config n → ℝ) {x : Config n} (hx : x ∈ region U) :
    (∏ i, (r i (x i))^3) * (K (send φ x) * ∏ i, g i (send φ x i)) =
      K (send φ x) * ∏ i, (r i (x i))^Δ * f i (x i) := by
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  refine congrArg (K (send φ x) * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have hp := (h i).pos _ (hx i)
  rw [send,he _ _ (hx i),← mul_assoc,← Real.rpow_natCast (r i (x i)) 3,← Real.rpow_add hp]
  congr 2
  push_cast
  ring

include h hu hf hg he in
theorem transform (K : Config n → ℝ) :
    (∫ y, K y * ∏ i, g i (y i)) =
      ∫ x, K (send φ x) * ∏ i, (r i (x i))^Δ * f i (x i) := by
  have hy (y : Config n) (hY : y ∉ send φ '' region U) :
      K y * (∏ i, g i (y i)) = 0 := by
    rw [send_image] at hY
    by_contra hn
    exact hY fun i => hg i (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i
      (Finset.mem_univ i))
  have ht (x : Config n) (hx : x ∉ region U) :
      K (send φ x) * (∏ i, (r i (x i))^Δ * f i (x i)) = 0 :=
    restrict_source (F := K ∘ send φ) hf (fun i u => r i u ^ Δ) hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy,change_all h hu,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero ht]
  exact setIntegral_congr_fun (region_measurable hu) fun _ hx => cancel h he K hx

include h hu hf he in
theorem transform_integrable (K : Config n → ℝ)
    (hi : Integrable (fun y => K y * ∏ i, g i (y i)) volume) :
    Integrable (fun x => K (send φ x) * ∏ i, (r i (x i))^Δ * f i (x i)) volume := by
  have hU := region_measurable hu
  have h₁ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
    (derivative h) (injective h) _).mp (hi.integrableOn (s := send φ '' region U))
  refine (integrableOn_iff_integrable_of_support_subset (s := region U) ?_).mp ?_
  · exact fun x hx => Classical.byContradiction fun hn =>
      hx (restrict_source (F := K ∘ send φ) hf (fun i u => r i u ^ Δ) hn)
  refine (integrableOn_congr_fun ?_ hU).mp h₁
  intro x hx
  dsimp only
  rw [jacobian h _ hx,smul_eq_mul]
  exact cancel h he K hx

end Integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end

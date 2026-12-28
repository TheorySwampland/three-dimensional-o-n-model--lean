module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear

/-! Termwise cancellation near a magnetic window. In the region where the
velocity is constant the exact coefficient, its strain, the quadratic part,
and the Taylor remainder all vanish separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Matrix
open Mesh


variable {n : ℕ} {x : Fin n → Point 2} {o a : Point 2} {r : ℝ} {v : Point 2 → Point 2}

/-- Constant on a neighborhood of every point in the closed ball. -/
def Flat (v : Point 2 → Point 2) (o : Point 2) (r : ℝ) (a : Point 2) : Prop :=
  ∀ p, ‖p-o‖ ≤ r → v =ᶠ[𝓝 p] fun _ => a

theorem Flat.jet (h : Flat v o r a) (p : Point 2) (hp : ‖p - o‖ ≤ r) :
    rigid v p = Chain.translation a := by
  have he := h p hp
  have hd : fderiv ℝ v p = 0 := by rw [he.fderiv_eq, fderiv_const_apply]
  have hs : angular 0 = 0 := by funext i; fin_cases i <;> simp [angular]
  simp only [rigid, Flux.jet, he.eq_of_nhds, hd, hs, map_zero, sub_zero, Chain.translation]

theorem Flat.flux (h : Flat v o r a) {p q u : Point 2}
    (hp : ‖p - o‖ ≤ r) (hq : ‖q - o‖ ≤ r) (hu : ‖u - o‖ ≤ r) :
    triangle v p q u = Chain.rigidFlux (Chain.translation a) p q u := by
  rw [← triangle_rigid]
  refine intervalIntegral.integral_congr fun s hs =>
    intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs ht
  have he := (h _ (point_le hp hq hu hs ht)).eq_of_nhds
  simp only [he, Chain.velocity, Chain.translation, map_zero, add_zero]

theorem Flat.term_zero (h : Flat v o r a) (hx : ∀ i, ‖x i-o‖ ≤ r)
    (b : Fin n → Chain.Label) : term v n x b = 0 := by
  rw [← Chain.coefficient_rigid (Chain.translation a) n x b]
  exact coefficient_congr (x := x) (J := rigid v) (I := triangle v)
    (K := fun _ => Chain.translation a) (H := Chain.rigidFlux (Chain.translation a))
    (fun i => h.jet (x i) (hx i))
    (fun i j k => h.flux (hx i) (hx j) (hx k)) b

theorem Flat.quadratic_zero (h : Flat v o r a) (hr : 0 ≤ r) :
    quadratic v o = 0 := by
  have he := h o (by simpa only [sub_self, norm_zero] using hr)
  have hd : fderiv ℝ v =ᶠ[𝓝 o] fun _ => 0 := by
    filter_upwards [he.eventuallyEq_nhds] with p hp
    rw [hp.fderiv_eq, fderiv_const_apply]
  have hq : hessian v o = 0 := by rw [hessian, hd.fderiv_eq, fderiv_const_apply]
  funext x
  simp [quadratic, hq]

theorem Flat.remainder_flat (h : Flat v o r a) (hr : 0 ≤ r) :
    Flat (remainder v o) o r 0 := by
  have he := h o (by simpa only [sub_self, norm_zero] using hr)
  have hd : fderiv ℝ v o = 0 := by rw [he.fderiv_eq, fderiv_const_apply]
  have hq := h.quadratic_zero hr
  intro p hp
  filter_upwards [h p hp] with y hy
  simp only [remainder, affine, hq, Pi.zero_apply, he.eq_of_nhds, hd,
    zero_apply, add_zero, hy, sub_self]

theorem Flat.all_zero {ψ : RealTest} (h : Flat (field (velocity ψ)) o r a) (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i-o‖ ≤ r) (hd : ∀ i j, radius (x i - x j) ≤ 1)
    (b : Fin n → Chain.Label) :
    coefficient ψ n x b = 0 ∧ Chain.weight n (strain (velocity ψ) o) x b = 0 ∧
      term (quadratic (field (velocity ψ)) o) n x b = 0 ∧
      term (remainder (field (velocity ψ)) o) n x b = 0 := by
  have hq : Flat (quadratic (field (velocity ψ)) o) o r 0 := by
    rw [h.quadratic_zero hr]
    exact fun _ _ => EventuallyEq.rfl
  have hc := (coefficient_near ψ hd b).trans (h.term_zero hx b)
  have he := (h.remainder_flat hr).term_zero hx b
  refine ⟨hc, ?_, hq.term_zero hx b, he⟩
  rw [coefficient_split ψ o hd b, hq.term_zero hx b, he, add_zero, add_zero] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Flux
end

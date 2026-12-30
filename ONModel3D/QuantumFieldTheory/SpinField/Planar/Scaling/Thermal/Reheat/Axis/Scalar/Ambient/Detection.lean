module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Result

/-! Detect the divergence by its axial norm at unit time and preserve the physical degree eight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open Infrared (cluster)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D Δ : ℝ}

theorem Germs.vector_zero {B : Reflection Q} {F : Entries} (g : Germs Q F) (h : Bounds B F D)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hl : 1/2 < Δ) (hu : Δ < 3/4)
    (hs : Scales Q Δ) (hc : Conformal (componentKernel Q) Δ) : h.vector 1 = 0 := by
  obtain ⟨v⟩ := g Δ hl hu hs hc
  have d := Infrared.Sphere.geometry hS hQ hs (by linarith only [hl]) hc
  have he := v.zero d.conformal d.bounded fun _ => Even.gap hS hQ hs hl hc
  refine Bounded.ext (v := B.vector) (h.property one_pos).1 B.span.zero_mem ?_
  intro p
  rw [(h.property one_pos).2.2,v.vanishes he 1 one_pos,inner_zero_left]

namespace TensorFamily

variable {K : Set (FieldLaw 2)} (L : TensorFamily K D)

open Classical in
/-- The squared norm of the divergence at unit time. -/
def detection (Q : FieldLaw 2) : ℝ := if hQ : Q ∈ K then ‖(L.bound Q hQ).vector 1‖^2 else 0

theorem detection_eq (hQ : Q ∈ K) : L.detection Q = ‖(L.bound Q hQ).vector 1‖^2 := by
  rw [detection,dite_eq_left hQ]

theorem detection_nonnegative (hQ : Q ∈ K) : 0 ≤ L.detection Q :=
  (sq_nonneg _).trans_eq (L.detection_eq hQ).symm

theorem detection_continuous : ContinuousOn L.detection K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (L.diagonal 1 (by norm_num)).congr fun x => (L.detection_eq x.property).symm

theorem detection_scale (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hsub : K ⊆ family S) (hQ : Q ∈ K)
    (hi : ∀ s, action s Q ∈ K) (r : ℝ) (hr : 0 < r) :
    L.detection (action (Real.log r) Q) = r^8 * ‖(L.bound Q hQ).vector r‖^2 := by
  rw [L.detection_eq (hi _)]
  have he := Plate.vector_norm_rescaled (L.bound Q hQ) (L.bound _ (hi (Real.log r)))
    hS hg hη hc hC (hsub hQ) hr
    (divergence_dilate Q r hr (L.shift Q hQ r hr (hi _)) (L.regular Q hQ)) one_pos
  rw [he,mul_one,mul_pow,← pow_mul]

theorem detection_exp (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hsub : K ⊆ family S) (hQ : Q ∈ K)
    (hi : ∀ s, action s Q ∈ K) (s : ℝ) :
    L.detection (action s Q) = Real.exp (8*s) * ‖(L.bound Q hQ).vector (Real.exp s)‖^2 := by
  simpa only [Real.log_exp,← Real.exp_natCast_mul,Nat.cast_ofNat] using
    L.detection_scale hS hg hη hc hC hsub hQ hi _ (Real.exp_pos s)

theorem divergence_zero (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hsub : K ⊆ family S) (hQ : Q ∈ K)
    (hi : ∀ s, action s Q ∈ K) (hz : ∀ R ∈ K, L.detection R = 0)
    (t : ℝ) (ht : 0 < t) (p : Probe) : divergence (L.tensor Q hQ) t p = 0 := by
  have he := L.detection_scale hS hg hη hc hC hsub hQ hi t ht
  rw [hz _ (hi _)] at he
  have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 8 ht.ne')))
  rw [← ((L.bound Q hQ).property ht).2.2 p,hv,inner_zero_left]

end TensorFamily

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

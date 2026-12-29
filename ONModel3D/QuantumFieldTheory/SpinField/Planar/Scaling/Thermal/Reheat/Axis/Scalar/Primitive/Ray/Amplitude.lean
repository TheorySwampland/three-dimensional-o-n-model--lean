module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primitive.Ray.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vacuum

/-! The vacuum trace amplitude is continuous on a family with a
common divergence bound and continuous two-time inner products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical
open scoped InnerProductSpace

theorem amplitude_continuousOn_of_mem (K : Set (FieldLaw 2)) [FirstCountableTopology K]
    (A : FieldLaw 2 → ℝ) (B : ∀ Q ∈ K, Reflection Q)
    (F : ∀ Q, Q ∈ K → Entries) (C : ℝ)
    (H : ∀ Q hQ, Bounds (B Q hQ) (F Q hQ) C)
    (ha : ∀ Q (hQ : Q ∈ K), A Q = (H Q hQ).amplitude)
    (hcont : ∀ t > (1/2:ℝ), ∀ s > (1/2:ℝ),
      Continuous fun x : K => ⟪(H x x.property).vector t, (H x x.property).vector s⟫_ℂ) :
    ContinuousOn A K := by
  have hc : Continuous (fun x : K => (H x x.property).amplitude) :=
    ray_norm_sq_continuous (E := fun x : K => (B x x.property).Space)
      (V := fun x : K => (H x x.property).vector) (t := 1/2)
      (by norm_num) (fun x => (H x x.property).continuous) (fun x => (H x x.property).bound)
      (fun t s ht hs => hcont t ht s hs)
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  change Continuous (fun x : K => A x)
  rw [show (fun x : K => A x) = (fun x : K => (H x x.property).amplitude) from
    funext fun x => ha x x.property]
  exact hc

theorem amplitude_continuousOn (K : Set (FieldLaw 2)) [FirstCountableTopology K]
    (A : FieldLaw 2 → ℝ) (B : ∀ Q, Reflection Q) (F : FieldLaw 2 → Entries) (C : ℝ)
    (H : ∀ Q ∈ K, Bounds (B Q) (F Q) C)
    (ha : ∀ Q (hQ : Q ∈ K), A Q = (H Q hQ).amplitude)
    (hcont : ∀ t > (1/2:ℝ), ∀ s > (1/2:ℝ),
      Continuous fun x : K => ⟪(H x x.property).vector t, (H x x.property).vector s⟫_ℂ) :
    ContinuousOn A K :=
  amplitude_continuousOn_of_mem K A (fun Q _ => B Q) (fun Q _ => F Q) C H ha hcont

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

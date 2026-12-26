module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Complex spin moments with labeled sites in the free state.
The two lists may contain repetitions and may intersect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Bridge.Arm
open NonGaussian.Threshold (betaChi_pos free_at_chi)

def siteMoment (ν : State) (p n : List Site) : ℂ :=
  ∫ σ, (p.map (fun i => (XY.point (σ i) : ℂ))).prod *
    starRingEnd ℂ (n.map (fun i => (XY.point (σ i) : ℂ))).prod ∂ν.toMeasure

private theorem labels_value (p : List Site) (z : Site → Circle) :
    (labels p z : ℂ) = (p.map fun i => (z i : ℂ)).prod := by
  induction p with
  | nil => exact Circle.coe_one
  | cons a p ih =>
    change ((z a * labels p z : Circle) : ℂ) = (z a : ℂ) * (p.map fun i => (z i : ℂ)).prod
    rw [Circle.coe_mul, ih]

/-- A single finite set suffices to read this charge for every state. -/
private theorem finite_siteMoment (p n : List Site) :
    ∃ (Λ : Finset Site) (q : XY.Charge ↥Λ),
      relabel Subtype.val q = labels p / labels n ∧ ∀ ν : State, siteMoment ν p n = XY.moment ν q := by
  let q := labels p / labels n
  have hq : LocalCharge q := (local_labels p).div (local_labels n)
  obtain ⟨Λ, hΛ, h⟩ := (hq.and (eventually_ge_atTop ({0} : Finset Site))).exists
  let r := relabel (retract (h (Finset.mem_singleton_self 0))) q
  have hr : relabel Subtype.val r = q := by
    apply DFunLike.ext
    intro z
    exact hΛ _ z (fun x hx => congrArg z (retract_val _ hx))
  refine ⟨Λ, r, hr, fun ν => integral_congr_ae ?_⟩
  filter_upwards with σ
  let z := fun i => XY.point (σ i)
  change (p.map (fun i => (z i : ℂ))).prod * starRingEnd ℂ (n.map (fun i => (z i : ℂ))).prod =
    (relabel Subtype.val r z : ℂ)
  rw [hr, ← labels_value p, ← labels_value n]
  change _ = ((labels p z / labels n z : Circle) : ℂ)
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem siteMoment_re (ν : State) (p n : List Site) :
    (siteMoment ν p n).re = readCharge ν (labels p / labels n) := by
  obtain ⟨Λ, q, he, hm⟩ := finite_siteMoment p n
  rw [← he, readCharge_moment, hm]

variable {ν : State}

theorem siteMoment_real (hν : IsFreeBoundaryState betaChi ν) (p n : List Site) :
    siteMoment ν p n = ((siteMoment ν p n).re : ℂ) := by
  obtain ⟨Λ, q, _, hm⟩ := finite_siteMoment p n
  rw [free_unique hν free_at_chi, hm]
  exact Complex.ext rfl (XY.free_moment_real betaChi_pos.le q)

theorem siteMoment_nonneg (hν : IsFreeBoundaryState betaChi ν) (p n : List Site) :
    0 ≤ (siteMoment ν p n).re := by
  rw [siteMoment_re, free_unique hν free_at_chi]
  exact ((local_labels p).div (local_labels n)).nonneg betaChi_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end

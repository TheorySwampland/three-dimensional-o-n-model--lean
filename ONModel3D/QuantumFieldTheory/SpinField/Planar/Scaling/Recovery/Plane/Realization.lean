module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior

/-! Test the field prediction by compact magnetic cylinders on the
other side, taking all limits on a single coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Filter MeasureTheory
open Separation.Transfer (Square)
open scoped Topology

open Critical QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] {I : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {U V : Set (Point 2)} {X Y : Field 2 → ℝ} {Z W : ℕ → Ω → ℝ}

/-- A single realization for both sides of the plane. The same
coupling also works after taking any fixed finite magnetic record. -/
structure Realization (ρ : Measure Ξ) (ν : Measure Ω) (μ : FieldLaw 2)
    (π : ℕ → Ξ → Ω) (G : Ξ → Field 2) (F : ℕ → Ω → Field 2) : Prop where
  mesh : ∀ n, MeasurePreserving (π n) ρ ν
  field : MeasurePreserving G ρ μ.toMeasure
  measurable : ∀ n, Measurable (F n)
  limit : ∀ f : SpinTest 2, TendstoInMeasure ρ
    (fun n ξ => F n (π n ξ) f) atTop (fun ξ => G ξ f)

omit [IsProbabilityMeasure ν] in
theorem Realization.square (r : Realization ρ ν μ π G F) (h : Cylinder U X) :
    Square ρ (fun n => X ∘ F n ∘ π n) (X ∘ G) :=
  ⟨h.memLp_comp ρ r.field.measurable,
    fun n => h.memLp_comp ρ ((r.measurable n).comp (r.mesh n).measurable),
    h.converges (fun n => (r.measurable n).comp (r.mesh n).measurable)
      r.field.measurable r.limit⟩

theorem dense (h : AEStronglyMeasurable[info U] X μ.toMeasure) (hx : MemLp X 2 μ.toMeasure)
    {ε : ℝ} (he : 0 < ε) :
    ∃ H : Field 2 → ℝ, Cylinder U H ∧
      (∫ ω, (X ω - H ω)^2 ∂μ.toMeasure) < ε := by
  obtain ⟨H,hH,hc⟩ := Strong.Exterior.dense μ h.stronglyMeasurable_mk.measurable
    ((memLp_congr_ae h.ae_eq_mk).mp hx) he
  refine ⟨H,hH,lt_of_eq_of_lt (integral_congr_ae ?_) hc⟩
  filter_upwards [h.ae_eq_mk] with ω hω
  rw [hω]

theorem Realization.tested (r : Realization ρ ν μ π G F)
    (J : Set.Iic (inferInstanceAs (MeasurableSpace (Field 2)))) (hi : I ≤ m)
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν)
    (hc : Square ρ (fun n => Z n ∘ π n) (X ∘ G))
    (hd : AEStronglyMeasurable[info V] (μ.toMeasure[X | J.val]) μ.toMeasure)
    (hs : ∀ H, Cylinder V H → ∀ n,
      ν[Z n * (H ∘ F n) | I] =ᵐ[ν] ν[Z n | I] * ν[H ∘ F n | I])
    (ht : ∀ H, Cylinder V H →
      μ.toMeasure[X * H | J.val] =ᵐ[μ.toMeasure] μ.toMeasure[X | J.val] * μ.toMeasure[H | J.val]) :
    Tested ρ (fun n => ν[Z n | I] ∘ π n) (μ.toMeasure[X | J.val] ∘ G) := by
  intro ε he
  obtain ⟨H,hH,he'⟩ := dense hd (hX.condExp one_le_two) he
  refine ⟨_,_,r.square hH,?_,?_⟩
  · exact (Strong.Extension.transport r.field (hX.condExp (m := J.val) one_le_two)
      (hH.memLp μ.toMeasure)).trans_lt he'
  · simp only [Function.comp_apply]
    rw [pull_across r.field J.property hX (hH.memLp μ.toMeasure) (ht H hH)]
    refine (pairing hc (r.square hH)).congr fun n => ?_
    exact (pull_across (r.mesh n) hi (hZ n)
      (hH.memLp_comp ν (r.measurable n)) (hs H hH n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end

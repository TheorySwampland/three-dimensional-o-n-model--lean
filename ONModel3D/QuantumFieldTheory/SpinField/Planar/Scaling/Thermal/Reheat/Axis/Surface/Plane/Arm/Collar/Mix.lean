module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Gram.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Event

/-! A bounded rule with controlled increments preserves a joint
magnetic limit along changing row laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Contact.Outer.Multiply
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Hole (Reading)
open scoped Topology

export Recovery.Plane.Arm.Collar (Reads Rule mix mix_value mix_wave eventually_fit
  integral_abs_le sum_abs_le mem_reads limit_memLp)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {a : ℕ → Spacing}
    {U : Ultrafilter ℕ} {D : Set ℂ} {b c : ℕ → Reading} {f g : Field 2 → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem reading_memLp [IsFiniteMeasure ρ] (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure)
    (b : ℕ → Reading) (i : ℕ) : MemLp (fun ξ => (b i).value (π i ξ)) 2 ρ :=
  MemLp.of_bound ((Magnetic.measurable_value (b i)).comp (hπ i).measurable).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le ((b i).le_one _))

theorem Reads.mix {K : ℝ} {h : ℝ → ℝ → ℝ} (hh : Rule K h)
    (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    (hb : Reads ρ π G a U D b f) (hc : Reads ρ π G a U D c g) :
    Reads ρ π G a U D (fun i => Recovery.Plane.Arm.Collar.mix h hh.le_one (b i) (c i)) (fun φ => h (f φ) (g φ)) := by
  refine ⟨?_,hh.measurable.comp (hb.2.1.prodMk hc.2.1),fun _ => hh.le_one _ _,?_⟩
  · filter_upwards [hb.1,hc.1] with i h₁ h₂ k hk
    exact (Finset.mem_union.mp hk).elim (h₁ k) (h₂ k)
  have hs := ((hb.2.2.2.sqrt.add hc.2.2.2.sqrt).const_mul K)
  simp only [Real.sqrt_zero,add_zero,mul_zero] at hs
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => ?_) hs
  have h₁ := (reading_memLp hπ b i).sub (limit_memLp hG hb.2.1 hb.2.2.1)
  have h₂ := (reading_memLp hπ c i).sub (limit_memLp hG hc.2.1 hc.2.2.1)
  have i₁ : Integrable (fun ξ => |(b i).value (π i ξ) - f (G ξ)|) ρ := (h₁.integrable one_le_two).abs
  have i₂ : Integrable (fun ξ => |(c i).value (π i ξ) - g (G ξ)|) ρ := (h₂.integrable one_le_two).abs
  calc
    _ ≤ ∫ ξ, K * (|(b i).value (π i ξ) - f (G ξ)| + |(c i).value (π i ξ) - g (G ξ)|) ∂ρ :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i₁.add i₂).const_mul K)
        (.of_forall fun ξ => hh.modulus _ _ _ _)
    _ = K * (∫ ξ, |(b i).value (π i ξ) - f (G ξ)| ∂ρ + ∫ ξ, |(c i).value (π i ξ) - g (G ξ)| ∂ρ) := by
      rw [integral_const_mul,integral_add i₁ i₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (integral_abs_le h₁) (integral_abs_le h₂)) hh.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

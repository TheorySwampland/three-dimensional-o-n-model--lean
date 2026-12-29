module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Reflected

/-! A classical slab is a time span with the same projected insertion
as its whole-plane slab operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {A : Whole ν →L[ℂ] Whole ν}

theorem SlabRead.interval {w : ℕ} (D : SlabRead w) :
    Measurable[observed 2 (upper 0 0 ∩ lower 0 w)] D.value := by
  classical
  apply measurable_observed D.measurable
  intro σ τ h
  let η : Config := fun x => if x ∈ upper 0 0 then σ x else τ x
  refine (dependsOn_of_observed D.upper_read (x := σ) (y := η) (fun x hx => ?_)).trans
    (dependsOn_of_observed D.lower_read (x := η) (y := τ) (fun x hx => ?_))
  · simp [η,hx]
  · by_cases hx' : x ∈ upper 0 0
    · simp [η,hx',h x ⟨hx',hx⟩]
    · simp [η,hx']

def SlabRead.toSpan (hν : IsFreeBoundaryState betaChi ν) {w : ℕ} (D : SlabRead w) :
    Span hν w (slab hν w D.value D.measurable D.bound) where
  value := D.complex
  measurable := Complex.continuous_ofReal.measurable.comp
    (D.interval.mono (observed_mono (fun x hx => by
      change 0 ≤ x 0 ∧ x 0 ≤ (w:ℤ) at hx
      change 0 ≤ x 0 ∧ x 0 ≤ (w:ℤ)+1
      omega)) le_rfl)
  bounded := D.bounded
  inserts := by
    intro V hV hb
    let W := translate (-(w:ℤ)) V
    have hW : Measurable[observed 2 (upper 0 1)] W := by
      have h := translate_upper hV (-(w:ℤ))
      rw [show -(w:ℤ)+((w:ℤ)+1) = 1 by omega] at h
      exact h
    have hbW : Bounded W := translated_bounded _ hb
    have he : translate w W = V := by
      dsimp only [W]
      rw [translate_add,add_neg_cancel,translate_zero]
    have he' : (fun σ => D.complex σ * V σ) = fun σ => D.complex σ * translate w W σ := by rw [he]
    have hG := (D.future.mono (observed_le 2 _) le_rfl).mul
      (translated_measurable w (hW.mono (observed_le 2 _) le_rfl))
    exact (observe_congr he' _ hG _ (D.bounded.mul (translated_bounded _ hbW))).trans
      (D.apply_project hν W (future_at_zero hW) hbW)

theorem Span.integral {n : ℕ} (a : Span hν n A) :
    (∫ σ, a.value σ ∂ν.toMeasure) = ⟪Ω(ν),A (Ω(ν))⟫ := by
  symm
  rw [← a.project_value,observe,project_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [UniqueCFT.Entropy.Planar.vacuum_ae face ν.toMeasure,
    (bounded_memLp ν (a.measurable.mono (observed_le 2 _) le_rfl) a.bounded).coeFn_toLp] with σ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply',map_one,one_mul]

theorem TestedSpan.reflection_integral {b : Bool} {j : Fin 3} {c : ℤ} {n : ℕ}
    (a : TestedSpan hν b j c n A) :
    ‖∫ σ, a.value σ * star (a.value (reflection j c σ)) ∂ν.toMeasure‖ ≤ 1 := by
  obtain ⟨C,hC,Q,hQ⟩ := a.reflected
  have he : (∫ σ, a.value σ * star (a.value (reflection j c σ)) ∂ν.toMeasure) =
      ∫ σ, Q.value σ ∂ν.toMeasure := integral_congr_ae (.of_forall fun σ => (hQ σ).symm)
  rw [he,Q.integral]
  have hΩ : ‖Ω(ν)‖ = 1 := UniqueCFT.Entropy.Planar.norm_vacuum face ν.toMeasure
  calc
    _ ≤ ‖Ω(ν)‖ * ‖C (Ω(ν))‖ := norm_inner_le_norm _ _
    _ ≤ 1 := by
      rw [hΩ,one_mul]
      exact (C.le_of_opNorm_le hC _).trans (by rw [one_mul,hΩ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end

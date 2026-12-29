module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Slab
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
import Mathlib.Tactic.Ring

/-! The padded comparison holds with arbitrary time words at the ends
and in the middle. A middle word adds its span to the slab displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step)
open scoped ComplexInnerProductSpace ComplexConjugate Real

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {b : Bool} {j : Fin 3} {c : ℤ} {A T B : Whole ν →L[ℂ] Whole ν}

theorem padded_span_compare (hj : j ≠ 0) {n s m : ℕ}
    (a : TestedSpan hν b j c n A) (z : TestedSpan hν b j c s T) (e : TestedSpan hν b j c m B)
    {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D D' : SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) j c)] D.value)
    (hD' : Measurable[observed 2 (half (!b) j c)] D'.value) :
    let k := l+r+w
    ‖⟪A.adjoint (Ω(ν)),(step hν ^ l) (slab hν (2*w) D.value D.measurable D.bound
       ((step hν ^ r) (T ((step hν ^ k) (B (Ω(ν)))))))⟫ -
      ⟪A.adjoint (Ω(ν)),(step hν ^ k) (T ((step hν ^ r) (slab hν (2*w) D'.value D'.measurable D'.bound
       ((step hν ^ l) (B (Ω(ν)))))))⟫‖ ≤
      √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (4*r+2*w+s:ℕ)) σ)|^2 ∂ν.toMeasure) := by
  let k := l+r+w
  let d := 4*r+2*w+s
  let p := n+2*l
  have hk : 0 < k := by omega
  let L := translate p D.complex
  let R := translate (p+d:ℕ) D'.complex
  let F := fun σ => L σ - R σ
  let W := (a.comp hj z hk).comp hj e hk
  let S := (((a.toSpan.comp (D.toSpan hν) hl).comp z.toSpan hr).comp e.toSpan hk)
  let S' := (((a.toSpan.comp z.toSpan hk).comp (D'.toSpan hν) hr).comp e.toSpan hl)
  have hcenter : n+2*l+2*w+2*r = n+2*k := by omega
  have hslab : n+2*k+s+2*r = p+d := by omega
  have hlast : n+2*k+s+2*r+2*w+2*l = n+2*k+s+2*k := by omega
  have hSL : S.value = fun σ => L σ * W.value σ := by
    funext σ
    simp only [S,L,W,TestedSpan.comp,Span.comp_value]
    change a.value σ * translate p D.complex σ * translate (n+2*l+2*w+2*r:ℕ) z.value σ *
      translate (n+2*l+2*w+2*r+s+2*k:ℕ) e.value σ = _
    rw [hcenter]
    ring
  have hSR : S'.value = fun σ => R σ * W.value σ := by
    funext σ
    simp only [S',R,W,TestedSpan.comp,Span.comp_value]
    change _ * _ * translate (n+2*k+s+2*r:ℕ) D'.complex σ *
      translate (n+2*k+s+2*r+2*w+2*l:ℕ) e.value σ = _
    rw [hlast,hslab]
    ring
  have hL : Measurable[observed 2 (half (!b) j c)] L :=
    translate_side hj _ (Complex.continuous_ofReal.measurable.comp hD)
  have hR : Measurable[observed 2 (half (!b) j c)] R :=
    translate_side hj _ (Complex.continuous_ofReal.measurable.comp hD')
  have hW : Measurable[observed 2 (half (!(!b)) j c)] W.value := by cases b <;> exact W.side
  have hLLp := bounded_memLp ν (hL.mono (observed_le 2 _) le_rfl) (D.bounded.comp _)
  have hRLp := bounded_memLp ν (hR.mono (observed_le 2 _) le_rfl) (D'.bounded.comp _)
  have hWLp := bounded_memLp ν (hW.mono (observed_le 2 _) le_rfl) W.bounded
  have hSquare := W.reflection_integral
  have hb := norm_le_of_reflected_le_one hν (b := !b) (hLLp.sub hRLp) hWLp (hL.sub hR) hW hSquare
  have heL := S.integral
  have heR := S'.integral
  rw [hSL] at heL
  rw [hSR] at heR
  change _ = ⟪Ω(ν),A ((step hν ^ l) (slab hν (2*w) D.value D.measurable D.bound
    ((step hν ^ r) (T ((step hν ^ k) (B (Ω(ν))))))))⟫ at heL
  change _ = ⟪Ω(ν),A ((step hν ^ k) (T ((step hν ^ r) (slab hν (2*w) D'.value D'.measurable D'.bound
    ((step hν ^ l) (B (Ω(ν))))))))⟫ at heR
  rw [← ContinuousLinearMap.adjoint_inner_left] at heL heR
  have hs : (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) =
      ∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂ν.toMeasure := by
    let G := fun σ => |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2
    have hmG : Measurable G := (D.measurable.sub
      (D'.measurable.comp (continuous_shift _).measurable)).abs.pow_const 2
    have hp := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (p:ℤ))
    have h := integral_map (μ := ν.toMeasure) hp.measurable.aemeasurable hmG.aestronglyMeasurable
    rw [hp.map_eq] at h
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans h.symm
    dsimp only [F,L,R,G]
    have hpd : translate (p+d:ℕ) D'.complex = translate p (translate d D'.complex) := by
      rw [translate_add,← Nat.cast_add]
    rw [hpd]
    change ‖(D.value (shift (Pi.single 0 (p:ℤ)) σ) : ℂ) -
      (D'.value (shift (Pi.single 0 (d:ℤ)) (shift (Pi.single 0 (p:ℤ)) σ)) : ℂ)‖^2 = _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hi : (∫ σ, L σ * W.value σ - R σ * W.value σ ∂ν.toMeasure) =
      (∫ σ, L σ * W.value σ ∂ν.toMeasure) - (∫ σ, R σ * W.value σ ∂ν.toMeasure) :=
    integral_sub (hLLp.integrable_mul hWLp) (hRLp.integrable_mul hWLp)
  change ‖_ - _‖ ≤ √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂ν.toMeasure)
  rw [← heL,← heR,← hi,← hs]
  change ‖∫ σ, F σ * W.value σ ∂ν.toMeasure‖ ≤ √(∫ σ, ‖F σ‖^2 ∂ν.toMeasure) at hb
  simpa only [F,sub_mul] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Slab
import Mathlib.Tactic.Ring

/-! Reflect the common endpoint word across the spatial cut.
The cost of interchanging the slab and middle word is bounded
by a time translation difference of the two slab readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics (shift continuous_shift)
open StatisticalMechanics.CenterPlane (observed observed_le)
open Recovery.Plane.Sheet.Mirror (half)
open Recovery.Plane.Sheet.Mirror.Time (SlabRead bounded_memLp translate translate_side)
open Surface.Plane (Whole step unitVector)
open Surface.Plane.Speed.Mirror (norm_le_of_reflected_le_one)
open Surface.Plane.Speed.Mirror.Time (Span TestedSpan)
open scoped ComplexInnerProductSpace ComplexConjugate Real
open scoped Topology

variable {β : Band} {b : Bool} {j : Fin 3} {c : ℤ}
    {A T B : Whole β →L[ℂ] Whole β}

theorem padded_span_compare (hj : j ≠ 0) {n s m : ℕ}
    (a : TestedSpan β b j c n A) (z : TestedSpan β b j c s T) (e : TestedSpan β b j c m B)
    {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D D' : SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) j c)] D.value)
    (hD' : Measurable[observed 2 (half (!b) j c)] D'.value) :
    let k := l+r+w
    ‖⟪A.adjoint ((unitVector β)),(step β ^ l) (slab β (2*w) D.value D.measurable D.bound
       ((step β ^ r) (T ((step β ^ k) (B ((unitVector β)))))))⟫ -
      ⟪A.adjoint ((unitVector β)),(step β ^ k) (T ((step β ^ r) (slab β (2*w) D'.value D'.measurable D'.bound
       ((step β ^ l) (B ((unitVector β)))))))⟫‖ ≤
      √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (4*r+2*w+s:ℕ)) σ)|^2 ∂(XY.freeState β).toMeasure) := by
  let k := l+r+w
  let d := 4*r+2*w+s
  let p := n+2*l
  have hk : 0 < k := by omega
  let L := translate p D.complex
  let R := translate (p+d:ℕ) D'.complex
  let F := fun σ => L σ - R σ
  let W := (a.comp hj z hk).comp hj e hk
  let S := (((a.toSpan.comp (span β D) hl).comp z.toSpan hr).comp e.toSpan hk)
  let S' := (((a.toSpan.comp z.toSpan hk).comp (span β D') hr).comp e.toSpan hl)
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
  have hLLp := bounded_memLp (XY.freeState β) (hL.mono (observed_le 2 _) le_rfl) (D.bounded.comp _)
  have hRLp := bounded_memLp (XY.freeState β) (hR.mono (observed_le 2 _) le_rfl) (D'.bounded.comp _)
  have hWLp := bounded_memLp (XY.freeState β) (hW.mono (observed_le 2 _) le_rfl) W.bounded
  have hSquare := W.reflection_integral
  have hb := norm_le_of_reflected_le_one β (b := !b) (hLLp.sub hRLp) hWLp (hL.sub hR) hW hSquare
  have heL := S.integral
  have heR := S'.integral
  rw [hSL] at heL
  rw [hSR] at heR
  change _ = ⟪(unitVector β),A ((step β ^ l) (slab β (2*w) D.value D.measurable D.bound
    ((step β ^ r) (T ((step β ^ k) (B ((unitVector β))))))))⟫ at heL
  change _ = ⟪(unitVector β),A ((step β ^ k) (T ((step β ^ r) (slab β (2*w) D'.value D'.measurable D'.bound
    ((step β ^ l) (B ((unitVector β))))))))⟫ at heR
  rw [← ContinuousLinearMap.adjoint_inner_left] at heL heR
  have hs : (∫ σ, ‖F σ‖^2 ∂(XY.freeState β).toMeasure) =
      ∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂(XY.freeState β).toMeasure := by
    let G := fun σ => |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2
    have hmG : Measurable G := (D.measurable.sub
      (D'.measurable.comp (continuous_shift _).measurable)).abs.pow_const 2
    have hp := Surface.Plane.shift_preserves β (Pi.single 0 (p:ℤ))
    have h := integral_map (μ := (XY.freeState β).toMeasure) hp.measurable.aemeasurable hmG.aestronglyMeasurable
    rw [hp.map_eq] at h
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans h.symm
    dsimp only [F,L,R,G]
    have hpd : translate (p+d:ℕ) D'.complex = translate p (translate d D'.complex) := by
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add,← Nat.cast_add]
    rw [hpd]
    change ‖(D.value (shift (Pi.single 0 (p:ℤ)) σ) : ℂ) -
      (D'.value (shift (Pi.single 0 (d:ℤ)) (shift (Pi.single 0 (p:ℤ)) σ)) : ℂ)‖^2 = _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hi : (∫ σ, L σ * W.value σ - R σ * W.value σ ∂(XY.freeState β).toMeasure) =
      (∫ σ, L σ * W.value σ ∂(XY.freeState β).toMeasure) - (∫ σ, R σ * W.value σ ∂(XY.freeState β).toMeasure) :=
    integral_sub (hLLp.integrable_mul hWLp) (hRLp.integrable_mul hWLp)
  change ‖_ - _‖ ≤ √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂(XY.freeState β).toMeasure)
  rw [← heL,← heR,← hi,← hs]
  change ‖∫ σ, F σ * W.value σ ∂(XY.freeState β).toMeasure‖ ≤ √(∫ σ, ‖F σ‖^2 ∂(XY.freeState β).toMeasure) at hb
  simpa only [F,sub_mul] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
import Mathlib.Tactic.Ring

/-! Matching the padded endpoint times reduces the difference to two
classical readings on the opposite side of a spatial mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step)
open scoped ComplexInnerProductSpace Real

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {b : Bool} {j : Fin 3} {m : ℤ} {A T B : Whole ν →L[ℂ] Whole ν}

theorem padded_compare (hj : j ≠ 0) (a : Tested hν b j m A) (z : Tested hν b j m T)
    (c : Tested hν b j m B) {l r w : ℕ} (hl : 0 < l) (hr : 0 < r) (D D' : SlabRead (2*w))
    (hD : Measurable[observed 2 (half (!b) j m)] D.value)
    (hD' : Measurable[observed 2 (half (!b) j m)] D'.value) :
    let n := l+r+w
    ‖⟪A.adjoint (Ω(ν)),(step hν ^ l) (slab hν (2*w) D.value D.measurable D.bound
       ((step hν ^ r) (T ((step hν ^ n) (B (Ω(ν)))))))⟫ -
      ⟪A.adjoint (Ω(ν)),(step hν ^ n) (T ((step hν ^ r) (slab hν (2*w) D'.value D'.measurable D'.bound
       ((step hν ^ l) (B (Ω(ν)))))))⟫‖ ≤
      √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (4*r+2*w:ℕ)) σ)|^2 ∂ν.toMeasure) := by
  let n := l+r+w
  let d := 4*r+2*w
  let L := translate (2*l:ℕ) D.complex
  let R := translate (2*l+d:ℕ) D'.complex
  let F := fun σ => L σ - R σ
  let W := a.word z c n n
  have hn : 0 < n := by omega
  have hL : Measurable[observed 2 (half (!b) j m)] L :=
    translate_side hj _ (Complex.continuous_ofReal.measurable.comp hD)
  have hR : Measurable[observed 2 (half (!b) j m)] R :=
    translate_side hj _ (Complex.continuous_ofReal.measurable.comp hD')
  have hbL : Bounded L := D.bounded.comp _
  have hbR : Bounded R := D'.bounded.comp _
  have hFm := hL.sub hR
  have hW : Measurable[observed 2 (half b j m)] W := a.word_side hj z c n n
  have hW' : Measurable[observed 2 (half (!(!b)) j m)] W := by cases b <;> exact hW
  have hWLp : MemLp W 2 ν.toMeasure :=
    bounded_memLp ν (hW.mono (observed_le 2 _) le_rfl) (a.word_bounded z c n n)
  have hLLp := bounded_memLp ν (hL.mono (observed_le 2 _) le_rfl) hbL
  have hRLp := bounded_memLp ν (hR.mono (observed_le 2 _) le_rfl) hbR
  have hb := norm_le_of_reflected_le_one hν (b := !b) (hLLp.sub hRLp) hWLp hFm hW'
    (by simpa only [W] using a.word_square hj z c hn hn)
  have hcenter : 2*l+2*w+2*r = 2*n := by omega
  have hlastL : 2*l+2*w+2*r+2*n = 2*n+2*n := by omega
  have hslabR : 2*n+2*r = 2*l+d := by omega
  have hlastR : 2*n+2*r+2*w+2*l = 2*n+2*n := by omega
  have heL := triple_slab_left a.toBlock z.toBlock c.toBlock D r hl hn
  have heR := triple_slab_right a.toBlock z.toBlock c.toBlock D' l hn hr
  rw [hlastL,hcenter] at heL
  rw [hlastR,hslabR] at heR
  have hleft : (∫ σ, a.value σ * L σ * translate (2*n:ℕ) z.value σ *
      translate (2*n+2*n:ℕ) c.value σ ∂ν.toMeasure) = ∫ σ, L σ * W σ ∂ν.toMeasure := by
    apply integral_congr_ae
    exact .of_forall fun σ => by dsimp [W,Tested.word]; ring
  have hright : (∫ σ, a.value σ * translate (2*n:ℕ) z.value σ * R σ *
      translate (2*n+2*n:ℕ) c.value σ ∂ν.toMeasure) = ∫ σ, R σ * W σ ∂ν.toMeasure := by
    apply integral_congr_ae
    exact .of_forall fun σ => by dsimp [W,Tested.word]; ring
  have hs : (∫ σ, ‖F σ‖^2 ∂ν.toMeasure) =
      ∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂ν.toMeasure := by
    let G := fun σ => |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2
    have hmG : Measurable G := (D.measurable.sub
      (D'.measurable.comp (continuous_shift _).measurable)).abs.pow_const 2
    have hp := Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (2*l:ℕ))
    have e := integral_map (μ := ν.toMeasure) hp.measurable.aemeasurable hmG.aestronglyMeasurable
    rw [hp.map_eq] at e
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans e.symm
    dsimp only [F,L,R,G]
    rw [Nat.cast_add,← translate_add]
    change ‖(D.value (shift (Pi.single 0 (2*l:ℕ)) σ) : ℂ) -
        (D'.value (shift (Pi.single 0 (d:ℤ)) (shift (Pi.single 0 (2*l:ℕ)) σ)) : ℂ)‖^2 = _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change ‖_ - _‖ ≤ √(∫ σ, |D.value σ - D'.value (shift (Pi.single 0 (d:ℤ)) σ)|^2 ∂ν.toMeasure)
  have hi : (∫ σ, L σ * W σ - R σ * W σ ∂ν.toMeasure) =
      (∫ σ, L σ * W σ ∂ν.toMeasure) - (∫ σ, R σ * W σ ∂ν.toMeasure) :=
    integral_sub (hLLp.integrable_mul hWLp) (hRLp.integrable_mul hWLp)
  rw [← heL,← heR,hleft,hright,← hi,← hs]
  change ‖∫ σ, F σ * W σ ∂ν.toMeasure‖ ≤ √(∫ σ, ‖F σ‖^2 ∂ν.toMeasure) at hb
  simpa only [F,sub_mul] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end

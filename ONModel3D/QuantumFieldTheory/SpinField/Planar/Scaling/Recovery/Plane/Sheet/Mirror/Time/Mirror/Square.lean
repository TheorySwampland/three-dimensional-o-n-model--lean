module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time
import Mathlib.Tactic.Ring

/-! Spatial reflection preserves the time order of a word. Its reflected
square uses the reflected contraction at each insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper mirror mirror_apply reindex)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step step_norm)
open scoped ComplexConjugate ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {b : Bool} {j : Fin 3} {m : ℤ} {A T B : Whole ν →L[ℂ] Whole ν}

theorem translate_side (hj : j ≠ 0) (s : ℤ) {F : Config → ℂ}
    (hF : Measurable[observed 2 (half b j m)] F) :
    Measurable[observed 2 (half b j m)] (translate s F) := by
  apply translate_read s hF
  intro x hx
  cases b <;> simpa [half,upper,lower,hj] using hx

theorem shift_reflection (hj : j ≠ 0) (m s : ℤ) (σ : Config) :
    shift (Pi.single 0 s) (reflection j m σ) = reflection j m (shift (Pi.single 0 s) σ) := by
  funext x
  change σ (mirror j m ((Pi.single 0 s : Site)+x)) = σ ((Pi.single 0 s : Site)+mirror j m x)
  apply congrArg σ
  funext i
  by_cases hi : i = j
  · subst i
    simp [mirror_apply,hj]
  · change axisReflection j (2*m) ((Pi.single 0 s : Site)+x) i =
      (Pi.single 0 s : Site) i + axisReflection j (2*m) x i
    simp [axisReflection,hi]

def Tested.word (a : Tested hν b j m A) (z : Tested hν b j m T) (c : Tested hν b j m B)
    (s t : ℕ) : Config → ℂ :=
  fun σ => a.value σ * translate (2*s:ℕ) z.value σ * translate (2*s+2*t:ℕ) c.value σ

theorem Tested.word_side (hj : j ≠ 0) (a : Tested hν b j m A) (z : Tested hν b j m T)
    (c : Tested hν b j m B) (s t : ℕ) : Measurable[observed 2 (half b j m)] (a.word z c s t) :=
  (a.side.mul (translate_side hj _ z.side)).mul (translate_side hj _ c.side)

theorem Tested.word_bounded (a : Tested hν b j m A) (z : Tested hν b j m T)
    (c : Tested hν b j m B) (s t : ℕ) : Bounded (a.word z c s t) :=
  (a.bounded.mul (z.bounded.comp _)).mul (c.bounded.comp _)

private theorem apply_le_one {C : Whole ν →L[ℂ] Whole ν} (hC : ‖C‖ ≤ 1) {x : Whole ν} (hx : ‖x‖ ≤ 1) :
    ‖C x‖ ≤ 1 := (C.le_of_opNorm_le hC x).trans (by rwa [one_mul])

private theorem step_pow_bound (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    ‖(step hν)^k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    change ‖((step hν)^k).comp (step hν)‖ ≤ 1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (step_norm hν))).trans ih

theorem Tested.word_square (hj : j ≠ 0) (a : Tested hν b j m A) (z : Tested hν b j m T)
    (c : Tested hν b j m B) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ‖∫ σ, a.word z c s t σ * conj (a.word z c s t (reflection j m σ)) ∂ν.toMeasure‖ ≤ 1 := by
  obtain ⟨A',hA',a',ha'⟩ := a.reflected
  obtain ⟨T',hT',z',hz'⟩ := z.reflected
  obtain ⟨B',hB',c',hc'⟩ := c.reflected
  have he : (fun σ => a.word z c s t σ * conj (a.word z c s t (reflection j m σ))) =
      fun σ => a'.value σ * translate (2*s:ℕ) z'.value σ * translate (2*s+2*t:ℕ) c'.value σ := by
    funext σ
    simp only [Tested.word,translate,Function.comp_apply,ha',hz',hc',map_mul,shift_reflection hj]
    ring
  rw [he,triple a' z' c' hs ht]
  have hΩ : ‖(Ω(ν))‖ ≤ 1 := (UniqueCFT.Entropy.Planar.norm_vacuum face ν.toMeasure).le
  have hL : ‖A'.adjoint (Ω(ν))‖ ≤ 1 := apply_le_one
    (by rw [LinearIsometryEquiv.norm_map]; exact hA') hΩ
  have hR : ‖(step hν ^ s) (T' ((step hν ^ t) (B' (Ω(ν)))))‖ ≤ 1 :=
    apply_le_one (step_pow_bound hν s) (apply_le_one hT' (apply_le_one (step_pow_bound hν t)
      (apply_le_one hB' hΩ)))
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end

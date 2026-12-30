module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced
import Mathlib.Tactic.Ring

/-! A displaced sample with remote endpoints is one pairing of two
bounded readings, each on its prescribed side of the reflection line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics hiding translate
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Recovery.Plane.Sheet.Mirror (OnSide)
open Light.Frequency (displacedSample)

open CenterPlane
open Mirror
open Mirror.Time (Block Span Tested TestedSpan)
open Recovery.Plane.Sheet.Mirror (half reflection)
open Recovery.Plane.Sheet.Mirror.Time (Bounded translate translate_add translate_side
  shift_reflection translated_bounded)
open scoped ComplexConjugate ComplexInnerProductSpace

variable {β : Band}

private theorem word_integral {a b l k v : ℕ} {A P Q B : Whole β →L[ℂ] Whole β}
    (s : Span β a A) (p : Block β P) (q : Block β Q) (e : Span β b B)
    (hl : 0 < l) (hk : 0 < k) (hv : 0 < v) :
    (∫ σ, s.value σ * translate (a + 2*l : ℕ) p.value σ *
      translate (a + 2*l + 2*k : ℕ) q.value σ *
      translate (a + 2*l + 2*k + 2*v : ℕ) e.value σ ∂(XY.freeState β).toMeasure) =
      ⟪(star A) ((unitVector β)), (step β ^ l * P * step β ^ k * Q * step β ^ v) (B ((unitVector β)))⟫ := by
  let T := (((s.comp p.toSpan hl).comp q.toSpan hk).comp e hv)
  have hvalue : T.value = fun σ => s.value σ * translate (a + 2*l : ℕ) p.value σ *
      translate (a + 2*l + 2*k : ℕ) q.value σ *
      translate (a + 2*l + 2*k + 2*v : ℕ) e.value σ := by
    simp only [T, Span.comp_value, Nat.add_zero]
    rfl
  have hi := T.integral
  rw [hvalue] at hi
  change _ = ⟪(unitVector β), (A * step β ^ l * P * step β ^ k * Q * step β ^ v * B) ((unitVector β))⟫ at hi
  simp only [mul_apply_eq_comp] at hi ⊢
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint] at hi
  exact hi

private theorem translated_reflection_integral {j : Fin 3} {b : Bool} {n : ℤ}
    {P : Whole β →L[ℂ] Whole β} (hj : j ≠ 0) (p : Tested β b j n P) (s : ℤ) :
    ‖∫ σ, translate s p.value σ * conj (translate s p.value (reflection j n σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 := by
  let F : Config → ℂ := fun σ => p.value σ * conj (p.value (reflection j n σ))
  have hp := p.side.mono (observed_le 2 _) le_rfl
  have hF : Measurable F := hp.mul
    (Complex.continuous_conj.measurable.comp (hp.comp (reflection_preserving β j n).measurable))
  have hm := shift_preserves β (Pi.single 0 s)
  have hchange := integral_map (μ := (XY.freeState β).toMeasure) hm.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hm.map_eq] at hchange
  have heq : (∫ σ, translate s p.value σ * conj (translate s p.value (reflection j n σ))
      ∂(XY.freeState β).toMeasure) = ∫ σ, F σ ∂(XY.freeState β).toMeasure := by
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans hchange.symm
    change p.value (shift (Pi.single 0 s) σ) *
      conj (p.value (shift (Pi.single 0 s) (reflection j n σ))) =
      p.value (shift (Pi.single 0 s) σ) *
      conj (p.value (reflection j n (shift (Pi.single 0 s) σ)))
    rw [shift_reflection hj]
  rw [heq]
  exact p.toTestedSpan.reflection_integral

theorem axial_integral (β : Band) {m n : ℤ} {L : ℕ} (hL : 0 < L)
    {x y : Whole β} (hx : Word.Prepared β false (0 : Fin 2).succ m x)
    (hy : Word.Prepared β false (0 : Fin 2).succ m y)
    {P Q : Whole β →L[ℂ] Whole β} (p : Tested β true (0 : Fin 2).succ n P)
    (q : Tested β false (0 : Fin 2).succ m Q) :
    ∃ F G : Config → ℂ, Bounded F ∧ Bounded G ∧
      Measurable[observed 2 (half false (0 : Fin 2).succ m)] F ∧
      Measurable[observed 2 (half true (0 : Fin 2).succ n)] G ∧
      ‖∫ σ, F σ * conj (F (reflection (0 : Fin 2).succ m σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ‖∫ σ, G σ * conj (G (reflection (0 : Fin 2).succ n σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs < L →
        displacedSample (step β) P Q x y L j =
          ∫ σ, F σ * translate (-2*j) G σ ∂(XY.freeState β).toMeasure := by
  obtain ⟨a, A, _, ⟨s⟩, rfl⟩ := hx
  obtain ⟨b, B, ⟨e⟩, _, rfl⟩ := hy
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  let W := (s.comp haxis q.toTestedSpan hL).comp haxis e hL
  let G := translate ((a : ℤ) + 2*L) p.value
  refine ⟨W.value, G, W.bounded, translated_bounded _ p.bounded, W.side,
    translate_side haxis _ p.side, W.reflection_integral,
    translated_reflection_integral haxis p _, ?_⟩
  intro j hj hjL
  let k := j.natAbs
  have hk : 0 < k := by
    change 0 < j.natAbs
    omega
  have hkL : k < L := hjL
  have hl : 0 < L-k := Nat.sub_pos_of_lt hkL
  have hstar : star (star A) = A := star_star A
  have hmid : translate (-2*j) G = translate (-2*j + ((a : ℤ) + 2*L)) p.value :=
    translate_add _ _ _
  have hW (σ : Config) : W.value σ = s.value σ * translate (a + 2*L : ℕ) q.value σ *
      translate (a + 2*L + 2*L : ℕ) e.value σ := by
    simp only [W, TestedSpan.comp, Span.comp_value, Nat.add_zero]
    rfl
  by_cases hpos : 0 ≤ j
  · have h₁ : ((a + 2*(L-k) : ℕ) : ℤ) = -2*j + ((a : ℤ) + 2*L) := by
      have he : (k : ℤ) = j := by rw [show k = j.natAbs from rfl, Int.natCast_natAbs, abs_of_nonneg hpos]
      omega
    have h₂ : a + 2*(L-k) + 2*k = a + 2*L := by omega
    have hi := word_integral s.toSpan p.toBlock q.toBlock e.toSpan hl hk hL
    rw [hstar] at hi
    rw [displacedSample, ite_eq_left hpos, ← hi]
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    change _ = W.value σ * translate (-2*j) G σ
    rw [h₂, h₁, hW σ, hmid]
    ring
  · have h₁ : ((a + 2*L + 2*k : ℕ) : ℤ) = -2*j + ((a : ℤ) + 2*L) := by
      have he : (k : ℤ) = -j := by
        rw [show k = j.natAbs from rfl, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hpos)]
      omega
    have h₂ : a + 2*L + 2*k + 2*(L-k) = a + 2*L + 2*L := by omega
    have hi := word_integral s.toSpan q.toBlock p.toBlock e.toSpan hL hk hl
    rw [hstar] at hi
    rw [displacedSample, ite_eq_right hpos, ← hi]
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    change _ = W.value σ * translate (-2*j) G σ
    rw [h₂, h₁, hW σ, hmid]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial
end

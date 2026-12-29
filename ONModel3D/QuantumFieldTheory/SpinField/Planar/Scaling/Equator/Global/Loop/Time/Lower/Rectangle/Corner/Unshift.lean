module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Distant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Unshift

/-! Distant discrete tests in the two negative axial directions
determine matrix coefficients and time commutation on the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter MeasureTheory
open Recovery.Plane.Cone
open Equator.Plane.Bridge (Config)
open Light.Plane (Hilbert Discrete family nested_le nested toWhole time toWhole_heat wholePower step
  step_norm count discrete_total time_dense Framed observe embed_vector embed_toWhole)
open Light.Ultra (act sections vector operators operator_vector)
open Light.Recover (pullback_inner)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

def far (p r : ℕ → ℕ) (ξ : sections (family ν)) : sections (family ν) :=
  Position.travel hν 0 false p (Position.travel hν 1 false r ξ)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht

theorem unshift (B : Ray.Ambient ν U →L[ℂ] Ray.Ambient ν U)
    (h : ∀ ξ η : sections (family ν), Discrete hν t ξ → Discrete hν t η →
      ∃ C : ℝ, ∀ p q r s : ℕ → ℕ,
        Ray.Beyond U t C p → Ray.Beyond U t C q → Ray.Beyond U t C r → Ray.Beyond U t C s →
        inner ℂ (vector U (far hν p r ξ)) (B (vector U (far hν q s η))) = 0) (x y : H) :
    inner ℂ (J x) (B (J y)) = 0 := by
  let S : Set H := {z | ∃ ξ, Discrete hν t ξ ∧ vector U ξ = J z}
  let A := time hν (nested_le U hW) ht (((1 : ℝ) : ℂ) * Complex.I)
  let D := wholePower (step hν) (step_norm hν) (count t 1)
  have hd (z : H) (ξ : sections (family ν)) (he : vector U ξ = J z) :
      vector U (act D ξ) = J (A z) := by
    dsimp only [A, D]
    rw [toWhole_heat hν hW ht (s := 1) one_pos, ← he, operator_vector]
  have htests : ∀ u ∈ A '' S, ∀ v ∈ A '' S, inner ℂ (J u) (B (J v)) = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨ξ, hξ, heξ⟩ := hu
    obtain ⟨η, hη, heη⟩ := hv
    obtain ⟨C, hC⟩ := h (act D ξ) (act D η) (hξ.delay (s := 1) one_pos) (hη.delay (s := 1) one_pos)
    apply Ray.heated hν 0 false ht hW (r := 1) one_pos u v
    refine ⟨C, fun p q hp hq => ?_⟩
    let P := Ray.move hν U 0 false p
    let Q := Ray.move hν U 0 false q
    let B' := P.adjoint * B * Q
    have hpair (l z : Ray.Ambient ν U) : inner ℂ l (B' z) = inner ℂ (P l) (B (Q z)) := by
      simp only [B', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (P (J (A u))) (B (Q (J (A v)))) = 0
    rw [← hpair]
    apply Ray.heated hν 1 false ht hW (r := 1) one_pos u v
    refine ⟨C, fun r s hr hs => ?_⟩
    change inner ℂ (Ray.move hν U 1 false r (J (A u))) (B' (Ray.move hν U 1 false s (J (A v)))) = 0
    rw [hpair, ← hd u ξ heξ, ← hd v η heη]
    change inner ℂ
      (Ray.move hν U 0 false p (Ray.move hν U 1 false r (vector U (act D ξ))))
      (B (Ray.move hν U 0 false q (Ray.move hν U 1 false s (vector U (act D η))))) = 0
    simpa only [Position.move_vector, far] using hC p q r s hp hq hr hs
  have hspan : (Submodule.span ℂ (A '' S)).topologicalClosure = ⊤ :=
    Crossing.total_image A (time_dense hν (nested_le U hW) ht (s := 1) one_pos) (discrete_total hν hW ht)
  exact Crossing.coefficients_of_total (J).toContinuousLinearMap B hspan htests x y

theorem commute_of_distant {P Q : Light.Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}
    (hs : 0 < s) (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y)
    (h : ∀ ξ η : sections (family ν), Discrete hν t ξ → Discrete hν t η →
      ∃ C : ℝ, ∀ p q r v : ℕ → ℕ,
        Ray.Beyond U t C p → Ray.Beyond U t C q → Ray.Beyond U t C r → Ray.Beyond U t C v →
        Crossing.Interpolated U (Crossing.R₀ t) s u
          (Crossing.wholeSample hν t W X Y (far hν p r ξ) (far hν q v η) s)) :
    Commute (time hν (nested_le U hW) ht u * observe hν (nested_le U hW) ht X *
      time hν (nested_le U hW) ht (-(u : ℂ))) (observe hν (nested_le U hW) ht Y) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  apply Crossing.commute_of_boundary hν (nested_le U hW) ht hs'
  intro x y
  apply sub_eq_zero.mp
  rw [← Crossing.physical_difference hν ht (nested_le U hW) hs' hP hQ hX hY,
    ← embed_toWhole hν hW ht x, ← embed_toWhole hν hW ht y, ← pullback_inner]
  refine unshift hν hW ht _ ?_ x y
  intro ξ η hξ hη
  obtain ⟨C, hC⟩ := h ξ η hξ hη
  refine ⟨C, fun p q r v hp hq hr hv => ?_⟩
  rw [pullback_inner, embed_vector, embed_vector]
  exact (Crossing.row_passage hν hW ht (hP.rowOn hW hX) _ _ (hC p q r v hp hq hr hv)).zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end

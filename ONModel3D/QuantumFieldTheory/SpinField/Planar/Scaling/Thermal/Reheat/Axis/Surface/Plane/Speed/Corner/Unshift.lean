module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Unshift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Unshift

/-! Simultaneous removal of distant translations along both axes of
the thermal plane. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (count Framed nested nested_le)
open Ultra (act sections vector operators operator_vector)
open Light.Recover (pullback_inner)
open Cone
open Recovery.Plane.Cone.Ray (Beyond)

variable (χ : ℕ → Band)

def far (p r : ℕ → ℕ) (ξ : sections (family χ)) : sections (family χ) :=
  Position.travel χ 0 false p (Position.travel χ 1 false r ξ)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ (nested_le U hW) ht
local notation "J" => toWhole χ hW ht

theorem unshift (B : Ray.Ambient χ U →L[ℂ] Ray.Ambient χ U)
    (h : ∀ ξ η : sections (family χ), Discrete χ t ξ → Discrete χ t η →
      ∃ C : ℝ, ∀ p q r s : ℕ → ℕ,
        Beyond U t C p → Beyond U t C q → Beyond U t C r → Beyond U t C s →
        inner ℂ (vector U (far χ p r ξ)) (B (vector U (far χ q s η))) = 0) (x y : H) :
    inner ℂ (J x) (B (J y)) = 0 := by
  let S : Set H := {z | ∃ ξ, Discrete χ t ξ ∧ vector U ξ = J z}
  let A := time χ (nested_le U hW) ht (((1 : ℝ) : ℂ) * Complex.I)
  let D := wholePower χ (count t 1)
  have hd (z : H) (ξ : sections (family χ)) (he : vector U ξ = J z) :
      vector U (act D ξ) = J (A z) := by
    dsimp only [A, D]
    rw [toWhole_heat χ hW ht (s := 1) one_pos, ← he, operator_vector]
  have htests : ∀ u ∈ A '' S, ∀ v ∈ A '' S, inner ℂ (J u) (B (J v)) = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨ξ, hξ, heξ⟩ := hu
    obtain ⟨η, hη, heη⟩ := hv
    obtain ⟨C, hC⟩ := h (act D ξ) (act D η) (hξ.delay (s := 1) one_pos) (hη.delay (s := 1) one_pos)
    apply Ray.heated χ 0 false ht hW (r := 1) one_pos u v
    refine ⟨C, fun p q hp hq => ?_⟩
    let P := Ray.move χ U 0 false p
    let Q := Ray.move χ U 0 false q
    let B' := P.adjoint * B * Q
    have hpair (l z : Ray.Ambient χ U) : inner ℂ l (B' z) = inner ℂ (P l) (B (Q z)) := by
      simp only [B', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (P (J (A u))) (B (Q (J (A v)))) = 0
    rw [← hpair]
    apply Ray.heated χ 1 false ht hW (r := 1) one_pos u v
    refine ⟨C, fun r s hr hs => ?_⟩
    change inner ℂ (Ray.move χ U 1 false r (J (A u))) (B' (Ray.move χ U 1 false s (J (A v)))) = 0
    rw [hpair, ← hd u ξ heξ, ← hd v η heη]
    change inner ℂ
      (Ray.move χ U 0 false p (Ray.move χ U 1 false r (vector U (act D ξ))))
      (B (Ray.move χ U 0 false q (Ray.move χ U 1 false s (vector U (act D η))))) = 0
    simpa only [Position.move_vector, far] using hC p q r s hp hq hr hs
  have hspan : (Submodule.span ℂ (A '' S)).topologicalClosure = ⊤ :=
    Lower.Crossing.total_image A (time_dense χ (nested_le U hW) ht (s := 1) one_pos) (discrete_total χ hW ht)
  exact Lower.Crossing.coefficients_of_total (J).toContinuousLinearMap B hspan htests x y

theorem commute_of_distant {P Q : Light.Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}
    (hs : 0 < s) (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y)
    (h : ∀ ξ η : sections (family χ), Discrete χ t ξ → Discrete χ t η →
      ∃ C : ℝ, ∀ p q r v : ℕ → ℕ,
        Beyond U t C p → Beyond U t C q → Beyond U t C r → Beyond U t C v →
        Lower.Crossing.Interpolated U (Lower.Crossing.R₀ t) s u
          (Crossing.wholeSample χ t W X Y (far χ p r ξ) (far χ q v η) s)) :
    Commute (time χ (nested_le U hW) ht u * observe χ (nested_le U hW) ht X *
      time χ (nested_le U hW) ht (-(u : ℂ))) (observe χ (nested_le U hW) ht Y) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  apply Crossing.commute_of_boundary χ (nested_le U hW) ht hs'
  intro x y
  apply sub_eq_zero.mp
  rw [← Crossing.physical_difference χ ht (nested_le U hW) hs' hP hQ hX hY,
    ← embed_toWhole χ hW ht x, ← embed_toWhole χ hW ht y, ← pullback_inner]
  refine unshift χ hW ht _ ?_ x y
  intro ξ η hξ hη
  obtain ⟨C, hC⟩ := h ξ η hξ hη
  refine ⟨C, fun p q r v hp hq hr hv => ?_⟩
  rw [pullback_inner, embed_vector, embed_vector]
  exact (Crossing.row_passage χ hW ht (hP.rowOn hW hX) _ _ (hC p q r v hp hq hr hv)).zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end

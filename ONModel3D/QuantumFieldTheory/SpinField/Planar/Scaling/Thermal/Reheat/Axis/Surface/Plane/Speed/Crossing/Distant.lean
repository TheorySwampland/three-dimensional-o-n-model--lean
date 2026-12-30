module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Unshift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Difference

/-! Distant discrete readings suffice for commutation at time u. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (count speed speed_pos speed_limit rowOn Framed nested nested_le)
open Lower.Crossing (R R_pos R_nat R_row R₀ R_atTop speed_lt_R)

open Lower.Crossing (Interpolated)

variable {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (τ : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}

open Recovery.Plane.Cone.Ray (Beyond)
open Cone.Position (travel)
open Light.Recover (pullback pullback_inner)

theorem commute_of_distant (hs : 0 < s) (hP : Framed (nested U W) t P)
    (hQ : Framed (nested U W) t Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y)
    (i : Fin 2) (b : Bool)
    (h : ∀ ξ η : sections (family τ), Discrete τ t ξ → Discrete τ t η →
      ∃ C : ℝ, ∀ p q : ℕ → ℕ, Beyond U t C p → Beyond U t C q →
        Interpolated U (R₀ t) s u (wholeSample τ t W X Y
          (travel τ i b p ξ) (travel τ i b q η) s)) :
    Commute (time τ (nested_le U hW) ht u * observe τ (nested_le U hW) ht X *
      time τ (nested_le U hW) ht (-(u:ℂ))) (observe τ (nested_le U hW) ht Y) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  apply commute_of_boundary τ (nested_le U hW) ht hs'
  intro x y
  apply sub_eq_zero.mp
  rw [← physical_difference τ ht (nested_le U hW) hs' hP hQ hX hY,
    ← embed_toWhole τ hW ht x,← embed_toWhole τ hW ht y,← pullback_inner]
  refine unshift_discrete τ hW ht i b _ ?_ x y
  intro ξ η hξ hη
  obtain ⟨C,hC⟩ := h ξ η hξ hη
  refine ⟨C,fun p q hp hq => ?_⟩
  rw [pullback_inner,embed_vector,embed_vector]
  exact (row_passage τ hW ht (hP.rowOn hW hX) _ _ (hC p q hp hq)).zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end

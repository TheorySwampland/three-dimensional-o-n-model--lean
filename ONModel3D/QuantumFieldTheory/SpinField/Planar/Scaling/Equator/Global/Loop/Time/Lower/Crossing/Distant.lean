module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Unshift

/-! A common time continuation only needs to be checked on distant discrete preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize push family nested nested_le)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}

open Recovery.Plane.Cone.Ray (Beyond)
open Recovery.Plane.Cone.Position (travel)
open Light.Plane (Discrete embed embed_vector embed_toWhole)
open Light.Recover (pullback pullback_inner)

theorem commute_of_distant (hs : 0 < s) (hP : Framed (nested U W) t P)
    (hQ : Framed (nested U W) t Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y)
    (i : Fin 2) (b : Bool)
    (h : ∀ ξ η : sections (family ν), Discrete hν t ξ → Discrete hν t η →
      ∃ C : ℝ, ∀ p q : ℕ → ℕ, Beyond U t C p → Beyond U t C q →
        Interpolated U (R₀ t) s u (wholeSample hν t W X Y
          (travel hν i b p ξ) (travel hν i b q η) s)) :
    Commute (time hν (nested_le U hW) ht u * observe hν (nested_le U hW) ht X *
      time hν (nested_le U hW) ht (-(u:ℂ))) (observe hν (nested_le U hW) ht Y) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  apply commute_of_boundary hν (nested_le U hW) ht hs'
  intro x y
  apply sub_eq_zero.mp
  rw [← physical_difference hν ht (nested_le U hW) hs' hP hQ hX hY,
    ← embed_toWhole hν hW ht x,← embed_toWhole hν hW ht y,← pullback_inner]
  refine unshift_discrete hν hW ht i b _ ?_ x y
  intro ξ η hξ hη
  obtain ⟨C,hC⟩ := h ξ η hξ hη
  refine ⟨C,fun p q hp hq => ?_⟩
  rw [pullback_inner,embed_vector,embed_vector]
  exact (row_passage hν hW ht (hP.rowOn hW hX) _ _ (hC p q hp hq)).zero

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

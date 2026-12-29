module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Crossing.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Raw

/-! From the ordered lattice approximants to spacetime commutation of physical readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter MeasureTheory StatisticalMechanics
open Complex (I)
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {D : Flow Light.Wave.Layer}
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s u : ℝ}

theorem commute_of_passage
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s:ℂ)*I) = (clock hν t).evolution V ((s:ℂ)*I))
    (hs : 0 < s) (hP : Framed V t P) (hQ : Framed V t Q)
    (hX : Light.Wave.On V P X) (hY : Light.Wave.On V Q Y)
    (h : ∀ x y : Hilbert hν hV ht, ∃ ξ η : sections Light.Wave.Layer,
      vector V ξ = realize hν hV ht x ∧ vector V η = realize hν hV ht y ∧
      Passage V s u (rawPlus D X Y ξ η s) (rawMinus D X Y ξ η s)) :
    Commute (time hν hV ht u * observe hν hV ht X * time hν hV ht (-(u:ℂ)))
      (observe hν hV ht Y) := by
  have he := evolution_eq_of_heat D (clock hν t) V (Light.Recover.digits_atTop hV) hheat
  apply commute_of_boundary hν hV ht hs
  intro x y
  obtain ⟨ξ,η,hξ,hη,hp⟩ := h x y
  refine hp.boundary ?_ ?_ (plus_continuous hν hV ht _ _ _ _ _)
    (minus_continuous hν hV ht _ _ _ _ _)
  · intro z hz hzs
    rw [plus_heat hν hV ht hz hzs hP hQ hX hY x y,← hξ,← hη,
      ← he (((s:ℂ)-z)*I) (by simpa using sub_pos.mpr hzs),← he (z*I) (by simpa),
      ← hheat s hs]
    exact rawPlus_tendsto D V X Y ξ η hz.le hzs.le
  · intro z hz hzs
    rw [minus_heat hν hV ht hz hzs hP hQ hX hY x y,← hξ,← hη,
      ← he (((s:ℂ)-z)*I) (by simpa using sub_pos.mpr hzs),← he (z*I) (by simpa),
      ← hheat s hs]
    exact rawMinus_tendsto D V X Y ξ η hz.le hzs.le

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Heat

/-! Whole-plane interpolation implies commutation with an arbitrary ambient reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Complex Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize push family nested nested_le
  toWhole embed_toWhole embed_vector)
open Light.Ultra
open NonGaussian (betaChi)
open Crossing (Passage rawPlus rawMinus Interpolated R₀ wholeSample latticeClock)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {D : Flow Light.Wave.Layer}
    {P : Patch} {X Y : operators Light.Wave.Layer}

theorem commute_of_passage {s u : ℝ}
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s : ℂ)*I) = (clock hν t).evolution V ((s : ℂ)*I))
    (hs : 0 < s) (hP : Framed V t P) (hX : Light.Wave.On V P X)
    (h : ∀ x y : Hilbert hν hV ht, ∃ ξ η : sections Light.Wave.Layer,
      vector V ξ = realize hν hV ht x ∧ vector V η = realize hν hV ht y ∧
      Passage V s u (rawPlus D X Y ξ η s) (rawMinus D X Y ξ η s)) :
    Commute (time hν hV ht u * observe hν hV ht X * time hν hV ht (-(u : ℂ)))
      (observe hν hV ht Y) := by
  have he := Crossing.evolution_eq_of_heat D (clock hν t) V (Light.Recover.digits_atTop hV) hheat
  apply Crossing.commute_of_boundary hν hV ht hs
  intro x y
  obtain ⟨ξ, η, hξ, hη, hp⟩ := h x y
  refine hp.boundary ?_ ?_ (Crossing.plus_continuous hν hV ht _ _ _ _ _)
    (Crossing.minus_continuous hν hV ht _ _ _ _ _)
  · intro z hz hzs
    rw [plus_heat hν hV ht hz hzs hP hX x y, ← hξ, ← hη,
      ← he (((s : ℂ)-z)*I) (by simpa using sub_pos.mpr hzs), ← he (z*I) (by simpa),
      ← hheat s hs]
    exact Crossing.rawPlus_tendsto D V X Y ξ η hz.le hzs.le
  · intro z hz hzs
    rw [minus_heat hν hV ht hz hzs hP hX x y, ← hξ, ← hη,
      ← he (((s : ℂ)-z)*I) (by simpa using sub_pos.mpr hzs), ← he (z*I) (by simpa),
      ← hheat s hs]
    exact Crossing.rawMinus_tendsto D V X Y ξ η hz.le hzs.le

theorem commute_of_whole {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    {s : ℕ} {u : ℝ} (hs : 0 < s) (hP : Framed (nested U W) t P) (hX : Light.Wave.On (nested U W) P X)
    (h : ∀ ξ η : sections (family ν), Interpolated U (R₀ t) s u (wholeSample hν t W X Y ξ η s)) :
    Commute (time hν (nested_le U hW) ht u * observe hν (nested_le U hW) ht X *
      time hν (nested_le U hW) ht (-(u : ℂ))) (observe hν (nested_le U hW) ht Y) := by
  have hn : Tendsto (fun i => ⌊Real.exp (t i)⌋₊) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop (n : ℝ)] with i hi
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hi
  refine commute_of_passage hν (nested_le U hW) ht (D := latticeClock hν t)
    (fun _ hs => Crossing.latticeClock_heat hν (nested_le U hW) ht hs)
    (show 0 < (s : ℝ) by exact_mod_cast hs) hP hX ?_
  intro x y
  obtain ⟨ξ, hξ⟩ := vector_surjective U hn (toWhole hν hW ht x)
  obtain ⟨η, hη⟩ := vector_surjective U hn (toWhole hν hW ht y)
  refine ⟨push ν ξ, push ν η, ?_, ?_,
    Crossing.row_passage hν hW ht (hP.rowOn hW hX) ξ η (h ξ η)⟩
  · rw [← embed_vector hν (nested_le U hW), hξ, embed_toWhole]
  · rw [← embed_vector hν (nested_le U hW), hη, embed_toWhole]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding

/-! The positive plane translations inherit the heat identities through the physical isometry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter MeasureTheory NonGaussian Recovery.Plane Recovery.Strong
open Equator.Loop.Time
open scoped Topology InnerProductSpace ComplexConjugate

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J" => Embedding.j r hν hS ha hl hn hu hv ht he
local notation "T" => fun s : ℝ => Embedding.translation hν hS ha hl (Pi.single 0 s)

include r hn hu hv ht he

theorem plane_heat_selfAdjoint {s : ℝ} (hs : 0 < s) : IsSelfAdjoint (T s) := by
  have hs' : 0 ≤ (((s : ℂ) * Complex.I)).im := by simpa using hs.le
  have htime : IsSelfAdjoint (Light.Plane.time hν hv (ht.mono_left hu) ((s:ℂ)*Complex.I)) := by
    rw [IsSelfAdjoint, ← Light.Plane.time_star hν hv (ht.mono_left hu) hs']
    simp
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪Embedding.translation hν hS ha hl (Pi.single 0 s) x, y⟫_ℂ =
    ⟪x, Embedding.translation hν hS ha hl (Pi.single 0 s) y⟫_ℂ
  rw [← (J).inner_map_map, ← (J).inner_map_map, ← Embedding.j_heat r hν hS ha hl hn hu hv ht he hs x,
    ← Embedding.j_heat r hν hS ha hl hn hu hv ht he hs y]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp htime).apply_clm _ _

theorem plane_heat_add {s u : ℝ} (hs : 0 < s) (hu' : 0 < u) : T (s+u) = T s * T u := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  change J (T (s+u) x) = J (T s (T u x))
  rw [← Embedding.j_heat r hν hS ha hl hn hu hv ht he (add_pos hs hu') x,
    ← Embedding.j_heat r hν hS ha hl hn hu hv ht he hs (T u x),
    ← Embedding.j_heat r hν hS ha hl hn hu hv ht he hu' x,
    Complex.ofReal_add, add_mul,
    Light.Plane.time_add hν hv (ht.mono_left hu) (by simpa using hs.le) (by simpa using hu'.le)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end

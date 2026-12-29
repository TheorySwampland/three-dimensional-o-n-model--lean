module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.FromHeat

/-! The magnetic time-zero space inherits the physical time evolution in the closed upper half-plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j magnetic j_inject j_heat magnetic_heat translation)
open Recovery.Strong.Mesh (field)
open scoped ComplexInnerProductSpace Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {Z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => field S Z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S Z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "T" => Light.Plane.time hν hv (ht.mono_left hu)
local notation "D" => Light.Plane.clock hν t
local notation "M" => Recovery.Plane.Embedding.magnetic r hν hS ha hl hn hu hv ht he

/-- Physical time evolution compressed to the magnetic time-zero space. -/
def clock (w : ℂ) : space Q →L[ℂ] space Q :=
  Light.Recover.pullback J (T w)

local notation "C" => clock r hν hS ha hl hn hu hv ht he

theorem clock_inner (w : ℂ) (x y : space Q) : ⟪x,C w y⟫ = ⟪J x,T w (J y)⟫ :=
  Light.Recover.pullback_inner J (T w) x y

include r hS ha hl hn he in
private theorem magnetic_time_mem {w : ℂ} (hw : 0 ≤ w.im) (x : space Q) :
    (D).dynamics V w (M x) ∈ LinearMap.range (M).toLinearMap := by
  have hK : IsClosed (LinearMap.range (M).toLinearMap : Set ((D).regular V)) :=
    (M).isometry.isClosedEmbedding.isClosed_range
  refine Light.Sector.dynamics_mem_of_heat D V (Light.Recover.digits_atTop hv)
    (LinearMap.range (M).toLinearMap) hK ?_ hw (LinearMap.mem_range_self _ _)
  intro s hs y hy
  obtain ⟨x',rfl⟩ := LinearMap.mem_range.mp hy
  change (D).dynamics V ((s : ℂ) * Complex.I) (M x') ∈ _
  rw [magnetic_heat r hν hS ha hl hn hu hv ht he hs]
  exact LinearMap.mem_range_self _ _

/-- The compressed clock intertwines actual physical time evolution, including real time. -/
theorem clock_intertwines {w : ℂ} (hw : 0 ≤ w.im) (x : space Q) : J (C w x) = T w (J x) := by
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp (magnetic_time_mem r hν hS ha hl hn hu hv ht he hw x)
  have hi : T w (J x) = J y := by
    apply (Light.Plane.inject hν hv (ht.mono_left hu)).injective
    rw [← Light.Plane.inject_time hν hv (ht.mono_left hu) hw,
      j_inject,j_inject]
    exact hy.symm
  suffices C w x = y by rw [this,hi]
  apply ext_inner_left ℂ
  intro u
  rw [clock_inner,hi,LinearIsometry.inner_map_map]

theorem clock_heat {s : ℝ} (hs : 0 < s) :
    C ((s : ℂ) * Complex.I) = translation hν hS ha hl (Pi.single 0 s) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (J).injective
  rw [clock_intertwines r hν hS ha hl hn hu hv ht he (by simpa using hs.le),
    j_heat r hν hS ha hl hn hu hv ht he hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end

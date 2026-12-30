module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Heat

/-! A later report vector is the clock applied to an earlier one. Hence the
distance of two widths does not grow with the time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization stationary)
open Equator.Loop.Time
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem place_time {s : ℝ} (hs : 0 < s) {X : Space Q}
    (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    place r hν hS ha hl hn hu hv ht he (Lp.compMeasurePreservingₗᵢ ℝ (move (Pi.single 0 s))
      (stationary hν hS ha hl _) X) =
      Light.Plane.time hν hv (ht.mono_left hu) (Complex.I * s) (place r hν hS ha hl hn hu hv ht he X) := by
  have h₁ := complexify_mirror (stationary hν hS ha hl (Pi.single 0 s)) X
  have h₂ := Margin.Sequence.project_timePull hν hS ha hl hn hs hX
  have hh := Margin.clock_heat r hν hS ha hl hn hu hv ht he hs
  rw [← hh] at h₂
  have hi : 0 ≤ ((s:ℂ) * Complex.I).im := by simpa using hs.le
  change Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he (Recovery.Plane.project Q
    (complexify Q (Lp.compMeasurePreservingₗᵢ ℝ (move (Pi.single 0 s)) (stationary hν hS ha hl _) X))) = _
  rw [← h₁]
  refine (congrArg _ h₂).trans ?_
  rw [Margin.clock_intertwines r hν hS ha hl hn hu hv ht he hi,mul_comm]
  rfl

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

theorem wave_time (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : τ ≤ x 0)
    {ε : Spacing} (hε : ε.val^η ≤ d*τ) (i j : Fin 3) {s : ℝ} (hs : 0 < s) :
    wave r hν hS ha hl hn hu hv ht he W Y k hk A ε (Pi.single 0 s + x) i j =
      Light.Plane.time hν hv (ht.mono_left hu) (Complex.I * s)
        (wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j) := by
  obtain ⟨hM,_⟩ := K.fine τ hτ hτ₁ ε.val ε.property hε
  have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
  have h := place_time r hν hS ha hl hn hu hv ht he hs
    (entry_future hν hS K hp hn' hl' hQ hτ hτ₁ hx hε i j)
  rw [hc.move] at h
  exact h

/-- The distance of two widths at all times from τ on. -/
theorem wave_far (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : τ ≤ x 0)
    {ε ε' : Spacing} (hε : ε.val^η ≤ d*τ) (hε' : ε'.val^η ≤ d*τ) (i j : Fin 3) :
    ‖wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j -
      wave r hν hS ha hl hn hu hv ht he W Y k hk A ε' x i j‖ ≤
        B * τ⁻¹^30 * (ε.val^η + ε'.val^η) := by
  let y : Point 2 := Function.update x 0 τ
  have hy : y 0 = τ := Function.update_self ..
  have h := wave_distance r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ (x := y)
    (by rwa [hy]) (by rwa [hy]) (by rwa [hy]) (by rwa [hy]) (ε := ε) (ε' := ε') i j
  rw [hy] at h
  rcases hx.eq_or_lt with hs | hs
  · have he : y = x := by
      funext l
      by_cases hl : l = 0
      · subst hl; rw [hy,hs]
      · exact Function.update_of_ne hl _ _
    rwa [he] at h
  have he : Pi.single 0 (x 0 - τ) + y = x := by
    funext l
    by_cases hl : l = 0
    · subst hl; simp [y]
    · simp [y,hl]
  have hs' : 0 < x 0 - τ := sub_pos.mpr hs
  have h₁ := wave_time r hν hS ha hl hn hu hv ht ‹_› K hp hn' hl' hQ hτ hτ₁ hy.ge hε i j hs'
  have h₂ := wave_time r hν hS ha hl hn hu hv ht ‹_› K hp hn' hl' hQ hτ hτ₁ hy.ge hε' i j hs'
  rw [he] at h₁ h₂
  rw [h₁,h₂,← map_sub]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans h
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine Light.Plane.time_norm hν hv (ht.mono_left hu) ?_
  simpa using hs'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end

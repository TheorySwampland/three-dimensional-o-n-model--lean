module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror

/-! The physical vectors of the report entries of two widths are close. The
bound grows like a power of the inverse time. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization reflected_complex mirror_preserving)
open Equator.Loop.Time
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space localSpace)
open Stress.Fixed.Construction.Response (mesh)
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

/-- The physical vector of a real functional of the field. -/
@[expose] def place (X : Space Q) : Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
  state r hν hS ha hl hn hu hv ht he (complexify Q X)

theorem place_inner {X Y : Space Q} (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q)
    (hY : complexify Q Y ∈ Recovery.Plane.futureSpace Q) :
    ⟪place r hν hS ha hl hn hu hv ht he X,place r hν hS ha hl hn hu hv ht he Y⟫ =
      ((inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ Selection.Letter.Packet.Field.Plane.zeroMirror
        (mirror_preserving hν hS hl) X) Y : ℝ) : ℂ) := by
  rw [← complexify_inner,← complexify_mirror,reflected_complex hν hS ha hl hn hX hY]
  exact LinearIsometry.inner_map_map _ _ _

theorem place_sub (X Y : Space Q) : place r hν hS ha hl hn hu hv ht he (X - Y) =
    place r hν hS ha hl hn hu hv ht he X - place r hν hS ha hl hn hu hv ht he Y := by
  simp only [place,state,map_sub]

theorem place_smul (c : ℝ) (X : Space Q) : place r hν hS ha hl hn hu hv ht he (c • X) =
    (c : ℂ) • place r hν hS ha hl hn hu hv ht he X := by
  have h : complexify Q (c • X) = (c : ℂ) • complexify Q X := by
    rw [map_smul]
    exact (Complex.coe_smul c _).symm
  simp only [place,state,h,map_smul]

theorem place_norm (X : Space Q) : ‖place r hν hS ha hl hn hu hv ht he X‖ ≤ ‖X‖ := by
  rw [← complexify_norm X]
  change ‖Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he (Recovery.Plane.project Q _)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _

/-- The norm of a future functional is its pairing with the reflection. -/
theorem place_sq {X : Space Q} (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    ‖place r hν hS ha hl hn hu hv ht he X‖^2 =
      inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ Selection.Letter.Packet.Field.Plane.zeroMirror
        (mirror_preserving hν hS hl) X) X := by
  have h := place_inner r hν hS ha hl hn hu hv ht he hX hX
  rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective (Eq.trans ?_ h)
  exact Complex.ofReal_pow _ _

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

/-- The physical vector of one report entry. -/
@[expose] def wave (W : Grid.Window) (Y : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (A : ℝ) (ε : Spacing)
    (x : Point 2) (i j : Fin 3) : Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
  place r hν hS ha hl hn hu hv ht he (entry Q W Y k hk (depth A ε.val) ε x i j)

include hν hS in
theorem entry_future (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hx : τ ≤ x 0)
    {ε : Spacing} (hε : ε.val^η ≤ d*τ) (i j : Fin 3) :
    complexify Q (entry Q W Y k hk (depth A ε.val) ε x i j) ∈ Recovery.Plane.futureSpace Q := by
  obtain ⟨hM,hs⟩ := K.fine τ hτ hτ₁ ε.val ε.property hε
  refine future_of_local (s := 203*ε.val*depth A ε.val) ?_
    (entry_local hν hS hp hn' hl' hQ W Y k hk hM ε x i j).1
  linarith only [hs,hx,hτ,mul_assoc 203 ε.val (depth A ε.val)]

/-- The vectors of two widths are close at every positive time up to one. -/
theorem wave_distance (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x : Point 2} (hx : 0 < x 0) (hx₁ : x 0 ≤ 1)
    {ε ε' : Spacing} (hε : ε.val^η ≤ d*x 0) (hε' : ε'.val^η ≤ d*x 0) (i j : Fin 3) :
    ‖wave r hν hS ha hl hn hu hv ht he W Y k hk A ε x i j -
      wave r hν hS ha hl hn hu hv ht he W Y k hk A ε' x i j‖ ≤
        B * (x 0)⁻¹^30 * (ε.val^η + ε'.val^η) := by
  have hf := entry_future hν hS K hp hn' hl' hQ hx hx₁ le_rfl hε i j
  have hf' := entry_future hν hS K hp hn' hl' hQ hx hx₁ le_rfl hε' i j
  obtain ⟨hM,_⟩ := K.fine _ hx hx₁ ε.val ε.property hε
  obtain ⟨hM',_⟩ := K.fine _ hx hx₁ ε'.val ε'.property hε'
  have hc := (entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε).sub
    (entry_covariant hν hS hp hn' hl' hQ W Y k hk hM' ε')
  have hh := (Recovery.Plane.futureSpace Q).sub_mem hf hf'
  rw [← map_sub] at hh
  rw [wave,wave,← place_sub]
  have hB := K.size
  have hpos : 0 ≤ B * (x 0)⁻¹^30 * (ε.val^η + ε'.val^η) := by
    have h₁ := Real.rpow_nonneg ε.property.le η
    have h₂ := Real.rpow_nonneg ε'.property.le η
    have h₃ := inv_nonneg.mpr hx.le
    positivity
  refine le_of_sq_le_sq ?_ hpos
  rw [place_sq r hν hS ha hl hn hu hv ht he hh,hc.reflected (mirror_preserving hν hS hl) x i j]
  refine (le_abs_self _).trans ?_
  have hs (l : Fin 3) : |timeSign l| = 1 := by unfold timeSign; split_ifs <;> norm_num
  rw [abs_mul,abs_mul,hs,hs,one_mul,one_mul]
  exact K.gap hS hp hn' hl' hQ (x 0) hx hx₁ ε ε' hε hε' _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end

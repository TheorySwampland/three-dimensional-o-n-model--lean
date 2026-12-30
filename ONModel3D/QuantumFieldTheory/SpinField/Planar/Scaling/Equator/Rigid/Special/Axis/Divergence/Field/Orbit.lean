module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift

/-! The components of the limit tensor are orbits of the clock and the plane
translations of the physical space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization stationary project planeSpace)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Radial (Plane upper Orbit)
open Local (cool)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Letter.Packet.Field.Annulus (move move_info move_add move_zero)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le normal thickness)
open scoped Topology ComplexInnerProductSpace

/-- The point of space at a time and a place of the plane. The order of the
two plane coordinates is the one of the physical network. -/
@[expose] def spatial (y : Plane) : Point 2 := ![0,y 1,y 0]

@[expose] def point (q : ℝ × Plane) : Point 2 := ![q.1,q.2 1,q.2 0]

theorem point_move (q : ℝ × Plane) (s : ℝ) (y : Plane) :
    point (q.1+s,q.2+y) = spatial y + (Pi.single 0 s + point q) := by
  funext i
  rw [Pi.add_apply,Pi.add_apply]
  fin_cases i <;> simp [point,spatial,add_comm]

private theorem zero_move {v : Point 2} (hv : v 0 = 0) :
    @Measurable (Field 2) (Field 2) zeroRecord zeroRecord (move v) := by
  intro s hs
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h := MeasurableSpace.measurableSet_iInf.mp hs n
  refine move_info v (fun y hy => ?_) h
  have he : normal (y - v) = normal y := by
    change (y-v) 0 = y 0
    rw [Pi.sub_apply,hv,sub_zero]
  have h₁ : 0 - thickness n < normal (y-v) := hy.1
  have h₂ : normal (y-v) < 0 + thickness n := hy.2
  rw [he] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

/-- A move along the plane commutes with the projection to time zero. -/
theorem project_plane {v : Point 2} (hv : v 0 = 0) (X : Lp ℂ 2 Q.toMeasure) :
    project Q (Lp.compMeasurePreservingₗᵢ ℂ (move v) (stationary hν hS ha hl v) X) =
      Recovery.Plane.Embedding.translation hν hS ha hl v (project Q X) := by
  have hm (w : Point 2) := stationary hν hS ha hl w
  have hin {w : Point 2} (hw : w 0 = 0) (x : planeSpace Q) :
      Lp.compMeasurePreservingₗᵢ ℂ (move w) (hm w) x.val ∈ planeSpace Q := by
    obtain ⟨g,hg,h⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g ∘ move w,hg.comp_measurable (zero_move hw),
      (Lp.coeFn_compMeasurePreserving x.val (hm w)).trans
        ((hm w).quasiMeasurePreserving.ae_eq_comp h)⟩
  have hcancel (x : Lp ℂ 2 Q.toMeasure) : Lp.compMeasurePreservingₗᵢ ℂ (move v) (hm v)
      (Lp.compMeasurePreservingₗᵢ ℂ (move (-v)) (hm (-v)) x) = x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ (move (-v)) (hm (-v)) x) (hm v),
      (hm v).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving x (hm (-v)))] with ω h₁ h₂
    refine h₁.trans (h₂.trans (congrArg (⇑x) ?_))
    rw [move_add,neg_add_cancel,move_zero]
  apply ext_inner_left ℂ
  intro u
  have hpair (x : Lp ℂ 2 Q.toMeasure) :
      ⟪u.val,Lp.compMeasurePreservingₗᵢ ℂ (move v) (hm v) x⟫ =
        ⟪Lp.compMeasurePreservingₗᵢ ℂ (move (-v)) (hm (-v)) u.val,x⟫ := by
    have h := (Lp.compMeasurePreservingₗᵢ ℂ (move v) (hm v)).inner_map_map
      (Lp.compMeasurePreservingₗᵢ ℂ (move (-v)) (hm (-v)) u.val) x
    rwa [hcancel] at h
  have hw : (-v) 0 = 0 := by rw [Pi.neg_apply,hv,neg_zero]
  change ⟪u,(planeSpace Q).orthogonalProjectionOnto _⟫ =
    ⟪u,(planeSpace Q).orthogonalProjectionOnto (Lp.compMeasurePreservingₗᵢ ℂ (move v) (hm v) (project Q X).val)⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,hpair,hpair]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (K := planeSpace Q) ⟨_,hin hw u⟩ X).symm

theorem place_plane (y : Plane) (X : Space Q) :
    place r hν hS ha hl hn hu (nested_le U hV) ht he
      (Lp.compMeasurePreservingₗᵢ ℝ (move (spatial y)) (stationary hν hS ha hl _) X) =
      plane hν hV (ht.mono_left hu) y (place r hν hS ha hl hn hu (nested_le U hV) ht he X) := by
  have h₁ := complexify_mirror (stationary hν hS ha hl (spatial y)) X
  have h₂ := project_plane hν hS ha hl (v := spatial y) (by simp [spatial]) (complexify Q X)
  have h₃ := MagneticNet.j_shift r hν hS ha hl hn hu hV ht he (Slice.chart y) (project Q (complexify Q X))
  rw [Recovery.Plane.Cone.Physical.translation_plane] at h₃
  have h₄ : (![0,(Slice.chart y).re,(Slice.chart y).im] : Point 2) = spatial y := rfl
  rw [h₄] at h₃
  change Recovery.Plane.Embedding.j r hν hS ha hl hn hu (nested_le U hV) ht he (project Q
    (complexify Q (Lp.compMeasurePreservingₗᵢ ℝ (move (spatial y)) (stationary hν hS ha hl _) X))) = _
  rw [← h₁]
  exact (congrArg _ h₂).trans h₃.symm

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

theorem stress_orbit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (i j : Fin 3) :
    Orbit (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) (plane hν hV (ht.mono_left hu))
      (fun q => stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A (point q) i j) where
  moves q hq s hs y := by
    have hq' : 0 < q.1 := hq
    let x := point q
    have hx : x 0 = q.1 := rfl
    let τ := min 1 q.1
    have hτ : 0 < τ := lt_min one_pos hq'
    have hτx : τ ≤ x 0 := min_le_right _ _
    have hfar : 0 < (point (q.1+s,q.2+y)) 0 := by
      change 0 < q.1+s
      linarith
    have h₁ := stress_limit r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ hfar i j
    have h₂ := (((plane hν hV (ht.mono_left hu) y) *
      cool (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) s).continuous.tendsto _).comp
      (stress_limit r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ (x := x) hq' i j)
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [widths_small K.rate (mul_pos K.room hτ)] with ε hε
    obtain ⟨hM,_⟩ := K.fine τ hτ (min_le_left _ _) ε.val ε.property hε
    have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
    have h₃ : wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε (Pi.single 0 s + x) i j =
        cool (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) s
          (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x i j) := by
      rcases hs.eq_or_lt with h | h
      · subst h
        rw [Pi.single_zero,zero_add,cool,Complex.ofReal_zero,zero_mul,Light.Plane.time_zero]
        rfl
      · rw [wave_time r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ hτ (min_le_left _ _)
          hτx hε i j h,cool,mul_comm]
    have h₄ := place_plane r hν hS ha hl hn hu hV ht he y (entry Q W Y k hk (depth A ε.val) ε (Pi.single 0 s + x) i j)
    rw [hc.move] at h₄
    rw [point_move]
    exact ((congrArg (plane hν hV (ht.mono_left hu) y) h₃).symm.trans h₄.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end

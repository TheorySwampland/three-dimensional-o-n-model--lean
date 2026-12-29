module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Scale

/-! A magnetic germ observed from both sides is fixed by radial
reflection. For an interior approximation x and an exterior
approximation y, apply reflection positivity to x minus the reflection
of y. The argument only acts on individual finite rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery.Layer.Match.Sphere (Positive)

variable {R T : Row} {x y v w : Magnetic Q}

theorem mirror_dist (hc : Stress.ConformalLaw Q Δ) (hR : R.good) (hT : T.good)
    (hx : RealizesRow R x) (hy : RealizesRow T y)
    (hv : RealizesRow (mirror Δ R) v) (hw : RealizesRow (mirror Δ T) w) :
    ‖v-w‖ = ‖x-y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    hv.inner hv,hv.inner hw,hw.inner hw,hx.inner hx,hx.inner hy,hy.inner hy,
    mirror_pair hc hR hR,mirror_pair hc hR hT,mirror_pair hc hT hT]

theorem cross (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hR : Supported interior R) (hT : Supported exterior T)
    (hx : RealizesRow R x) (hy : RealizesRow T y)
    (hv : RealizesRow (mirror Δ R) v) (hw : RealizesRow (mirror Δ T) w) :
    dist v y ≤ 2 * dist x y := by
  have hy' : RealizesRow (mirror Δ (mirror Δ T)) y := by
    rwa [mirror_twice (exterior_good hT)]
  have hm : RealizesRow (mirror Δ (R.join (mirror Δ T) 1 (-1))) (v-y) := by
    have h := hv.sub hy'
    exact h
  have hs : 0 ≤ ⟪x-w,v-y⟫_ℝ := by
    rw [(hx.sub hw).inner hm]
    exact mirror_positive hp hc (hR.join (mirrored_in hT Δ) _ _) (hx.sub hw).square
  have hn : ‖v-y‖ ≤ ‖(x-w)+(v-y)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real]
    linarith only [hs,sq_nonneg ‖x-w‖]
  rw [show x-w+(v-y) = (x-y)+(v-w) by abel] at hn
  rw [dist_eq_norm,dist_eq_norm,two_mul]
  exact hn.trans ((norm_add_le _ _).trans_eq
    (congrArg (‖x-y‖ + ·) (mirror_dist hc (interior_good hR) (exterior_good hT) hx hy hv hw)))

theorem fixed (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hi : AEStronglyMeasurable[info interior] v Q.toMeasure)
    (ho : AEStronglyMeasurable[info exterior] v Q.toMeasure)
    (hR : R.good) (hx : RealizesRow R x) (hy : RealizesRow (mirror Δ R) y) :
    ⟪v,y⟫_ℝ = ⟪v,x⟫_ℝ := by
  let A : Set (Magnetic Q × Magnetic Q) := {z | ⟪z.1,y⟫_ℝ = ⟪z.2,x⟫_ℝ}
  have hA : IsClosed A := isClosed_eq (continuous_fst.inner continuous_const)
    (continuous_snd.inner continuous_const)
  suffices h : (v,v) ∈ closure A by rwa [hA.closure_eq] at h
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  have hd : 0 < ε/6 := by positivity
  obtain ⟨I,i,hI,hi',hi''⟩ := approximate_row hi hd
  obtain ⟨O,o,hO,ho',ho''⟩ := approximate_row ho hd
  obtain ⟨j,hj⟩ := row_vector (mirror_square hc (interior_good hI) hi'.square)
  obtain ⟨k,hk⟩ := row_vector (mirror_square hc (exterior_good hO) ho'.square)
  refine ⟨(i,j),?_,?_⟩
  · change ⟪i,y⟫_ℝ = ⟪j,x⟫_ℝ
    rw [hi'.inner hy,hj.inner hx,← mirror_pair hc (interior_good hI) (mirror_good hR Δ),
      mirror_twice hR]
  have hb := cross hp hc hI hO hi' ho' hj hk
  rw [Prod.dist_eq]
  change max (dist v i) (dist v j) < ε
  have ht := dist_triangle i v o
  have ht' := dist_triangle v o j
  rw [dist_comm i v] at ht
  rw [dist_comm o j] at ht'
  exact max_lt (by linarith only [hi'',he]) (by linarith only [ht,ht',hi'',ho'',hb,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end

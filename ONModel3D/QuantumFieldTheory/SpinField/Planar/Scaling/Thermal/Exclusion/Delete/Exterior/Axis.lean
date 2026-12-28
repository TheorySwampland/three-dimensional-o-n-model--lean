module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Curve

/-! The same exterior test estimate that bounds a radial vector also
bounds the mixed pairing of an arbitrary Borel probe. The pullback of
the distant point is computed before taking the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}

structure Axis (C : Frame P l) (T : ℝ → P.E →L[ℝ] P.E) (ξ : ℝ → P.E)
    (N : ι → ℕ) (d b B : ℝ) : Prop where
  separation : 8 < b
  price : 0 < B
  curve : Curve P ξ T d
  injective : ∀ t > (0:ℝ), Function.Injective (T t)
  test : ∀ s > (0:ℝ), Tested C (T (b*s)) (fun i => ⌊s * N i⌋₊)
    (fun i => ⌊b*s * N i⌋₊) B

variable {C : Frame P (u : Filter ι)}

theorem Axis.decay (h : Axis C T ξ N d b B) (hk : PointField C ξ d K)
    (ht : Current.BoundedTwist) (hn : Tendsto N ↑u atTop) :
    ∃ D L : ℝ, Decay ↑u atTop N (shifted N K d) d D L := by
  have hb : 0 < b := lt_trans (by norm_num) h.separation
  obtain ⟨A,hA,L,hL,hbound⟩ := h.curve.bound hb
  refine ⟨B*A,L,mul_pos h.price hA,fun s hs X hx y hy hy' => ?_⟩
  obtain ⟨hr,hp⟩ := split_radius hn hs h.separation
  have hbs := mul_pos hb hs
  have hz := (mul_lt_mul_of_pos_right hL hs).trans hy'
  have hu : Priced ↑u (fun i => ⌊s * N i⌋₊) X 1 := hx
  obtain ⟨x,hx',he⟩ := (h.test s hs).factor ht hr hp (h.injective _ hbs)
    h.price.le zero_lt_one hu
  obtain ⟨D,_,hv⟩ := hu.bound ht hr hp zero_lt_one
  refine ⟨_,hk.mixed hn hbs hz (radius_limit hn hbs) (hp.mono fun _ hi => by omega)
    hu he hv,?_⟩
  rw [mul_one] at hx'
  rw [Real.rpow_neg hy.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hy _)).mpr
  rw [mul_comm,← abs_of_pos (Real.rpow_pos_of_pos hy (2*d)),← abs_mul,
    ← real_inner_smul_right,← ContinuousLinearMap.adjoint_inner_right,mul_assoc B]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul hx' (hbound _ hs _ hy')
    (norm_nonneg _) h.price.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

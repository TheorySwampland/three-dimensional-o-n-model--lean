module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import Mathlib.Tactic.Linarith

/-! Translate the second endpoint to the origin before reading
the annular insertion. This uses only stationarity and does not
require any spatial symmetry of the primitive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero)
open Selection.Observation.Estimate.Single (spin)

variable {F : Frame} {L u v : ℝ} {w : Site}

def traceRatio (F : Frame) (w : Site) (X : Observable) :=
  (∫ σ, (X * traceWord w) σ ∂F.ν.toMeasure) /
    (∫ σ, traceWord w σ ∂F.ν.toMeasure)

theorem traceWord_bound (w : Site) : IsBoundedObservable (traceWord w) :=
  (coordinate_bounded 0 0).mul ((coordinate_bounded 0 0).translate w)

theorem traceWord_shift (w : Site) : shift w (traceWord (-w)) = traceWord w := by
  change shift w (spin 0) * shift w (shift (-w) (spin 0)) = _
  rw [shift_shift,add_neg_cancel,shift_zero,mul_comm]
  rfl

theorem traceTerm_shift (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : IsBoundedObservable F.A) (w z : Site) :
    F.traceTerm w (w+z) = F.traceTerm (-w) z := by
  have hb := traceWord_bound (-w)
  have he : shift w (shift z F.A * traceWord (-w)) = shift (w+z) F.A * traceWord w := by
    change shift w (shift z F.A) * shift w (traceWord (-w)) = _
    rw [shift_shift,traceWord_shift]
  rw [traceTerm,traceTerm,← Construction.Displacement.shift_mean (X := shift z F.A * traceWord (-w)) hν
    ((ha.translate z).mul hb).1 w,← Construction.Displacement.shift_mean hν hb.1 w,
    he,traceWord_shift]

theorem traceRatio_layer (ha : IsBoundedObservable F.A) (r : ℕ) (f : Site → ℝ) (w : Site) :
    F.traceRatio w (Count.layer r f F.A) =
      ∑ z ∈ Count.annulus r, f z * F.traceTerm w z := by
  have hi (z : Site) (_ : z ∈ Count.annulus r) :
      Integrable (fun σ => f z * (shift z F.A * traceWord w) σ) F.ν.toMeasure :=
    (((ha.translate z).mul (traceWord_bound w)).integrable F.ν).const_mul _
  have he (σ) : (Count.layer r f F.A * traceWord w) σ =
      ∑ z ∈ Count.annulus r, f z * (shift z F.A * traceWord w) σ := by
    simp only [Count.layer,Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_mul,mul_assoc]
  simp only [traceRatio,he,integral_finsetSum _ hi,integral_const_mul,Finset.sum_div,
    traceTerm,mul_div_assoc]

private theorem move_layer (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (hR : 128 ≤ u*exp F.t) (hL : ‖F.position w‖ + 32*v ≤ L) (g : Site → ℝ) :
    (∑ z ∈ box (F.extent L), (F.clip v - F.clip u) (z-w) * g z) =
      ∑ z ∈ Count.annulus (Count.inner (exp F.t) u), (F.clip v - F.clip u) z * g (w+z) := by
  let S := Count.annulus (Count.inner (exp F.t) u)
  have hs : S.image (w + ·) ⊆ box (F.extent L) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [Critical.mem_box_norm]
    refine (norm_add_le w y).trans (le_trans ?_ (Nat.le_ceil _))
    rw [position_norm] at hL
    have ht := mul_le_mul_of_nonneg_right hL (exp_pos F.t).le
    rw [add_mul,div_mul_cancel₀ _ (exp_pos _).ne'] at ht
    linarith only [Count.inner_outer hR hy, ht, hR,
      mul_le_mul_of_nonneg_right hv.1 (exp_pos F.t).le,norm_nonneg w]
  rw [← Finset.sum_subset hs (fun z _ hz => ?_),Finset.sum_image
    (fun _ _ _ _ h => add_left_cancel h)]
  · simp only [add_sub_cancel_left,S]
  have hn : z-w ∉ S := fun h => hz (Finset.mem_image.mpr ⟨z-w,h,add_sub_cancel ..⟩)
  rw [Pi.sub_apply,(F.clip_cut hu).gap (F.clip_cut (hu.trans_le hv.1))
    (exp_pos _) hR hv _ hn,sub_self,zero_mul]

theorem traceSum_gap (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : IsBoundedObservable F.A) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (hR : 128 ≤ u*exp F.t) (hL : ‖F.position w‖ + 32*v ≤ L) :
    F.traceSum L u w - F.traceSum L v w =
      F.traceRatio w (F.annular u v) + F.traceRatio (-w) (F.annular u v) := by
  have h₀ : ‖F.position 0‖ + 32*v ≤ L := by
    rw [position_zero,norm_zero]
    linarith only [hL,norm_nonneg (F.position w)]
  have h := move_layer hu hv hR h₀ (F.traceTerm w)
  simp only [sub_zero,zero_add] at h
  rw [traceSum_sub hu hv.1 (by linarith only [hu,hv.1,hL]),h,
    move_layer hu hv hR hL,annular,traceRatio_layer ha,traceRatio_layer ha]
  simp only [traceTerm_shift hν ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end

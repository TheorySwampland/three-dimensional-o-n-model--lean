module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Compact radial cutoffs converge to the original hemisphere vector with a common exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}

open Dyson (sweep)
open Polar (tame_closed tame_scale tame_sweep expVector_tendsto)
variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ χ : Plane → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}


private theorem diagonal {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Exhausts Δ 1 (fun n => (upper (3-Δ) n).cut (k n)) (future.indicator (Sphere.weight (3-Δ))) where
  window n := ((upper (3-Δ) n).window _).window
  le n := bound _ _ _
  tendsto x := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ future
    · filter_upwards [hk.eventually (curb_eventually hx),
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2)] with n hn ha
      rw [indicator_of_mem hx,Upper.cut_apply,hn,mul_one,profile,
        smoothTransition.one_of_one_le (by linarith only [ha]),mul_one]
    refine .of_forall fun n => ?_
    have hz : (k n:ℝ) * x 0 ≤ 1 :=
      (mul_nonpos_of_nonneg_of_nonpos (k n).cast_nonneg (not_lt.mp hx)).trans zero_le_one
    simp only [indicator_of_notMem hx,Upper.cut_apply,curb_zero hz,mul_zero]

theorem sweep_limit (a : ∀ n, Datum hu ht hm n) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (fun n => sweep ht (a n).initial) atTop (𝓝 (Sphere.half hu)) := by
  have p (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ dist (sweep ht (a n).initial)
      (reading hu ((upper (3-Δ) n).cut i)) ≤ 1/(n+1 : ℝ) := by
    have hx := (a n).density.limit hΔ (upper (3-Δ) n).exhaust
    obtain ⟨i,hi,he⟩ := ((eventually_ge_atTop n).and
      (Metric.tendsto_nhds.mp hx (1/(n+1:ℝ)) (by positivity))).exists
    exact ⟨i,hi,(dist_comm _ _).trans_le he.le⟩
  choose k hk hd using p
  have hz := (Disk.half_reads hu hΔ).limit hΔ (diagonal
    (show Tendsto k atTop atTop from tendsto_atTop_mono hk tendsto_id))
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.mp hz)
  rw [zero_add] at hi
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hi)
  exact (dist_triangle _ _ _).trans (add_le_add (hd n) le_rfl)

def scale (Δ T : ℝ) := (|T|+1)*(π*√(size Δ+1))

theorem scale_pos (Δ T : ℝ) : 0 < scale Δ T :=
  mul_pos (by positivity) (mul_pos pi_pos (sqrt_pos_of_pos
    (add_pos_of_nonneg_of_pos (size_nonneg Δ) zero_lt_one)))

theorem Datum.total (a : Datum hu ht hm n) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (T : ℝ) :
    Tame Q.toMeasure rate (scale Δ T) (T • sweep ht a.initial : Lp ℝ 2 Q.toMeasure) := by
  have hh : Tame Q.toMeasure rate (√(size Δ+1)) a.initial :=
    (tame_closed Q _).mem_of_tendsto a.limit (.of_forall fun i => a.tame hu hr hΔ i)
  exact tame_scale (tame_sweep ht hh) T

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : Planar.Recovery.Plane.space Q →ₗᵢ[ℂ] H)

theorem vector_limit (a : ∀ n, Datum hu ht hm n)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1) (T : ℝ)
    (he : MemLp (fun w => exp ((T • Sphere.half hu : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure) :
    Tendsto (fun n => j (expVector (((a n).total hu hr hΔ T).exp_mem rate_pos (scale_pos Δ T))))
      atTop (𝓝 (j (expVector he))) := by
  have p := (sweep_limit hu a ⟨hΔ.1,by linarith only [hΔ.2]⟩).const_smul T
  have hb := fun n => (a n).total hu hr hΔ T
  exact expVector_tendsto (scale_pos Δ T) hb
    ((tame_closed Q _).mem_of_tendsto p (.of_forall hb)) p j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial
end

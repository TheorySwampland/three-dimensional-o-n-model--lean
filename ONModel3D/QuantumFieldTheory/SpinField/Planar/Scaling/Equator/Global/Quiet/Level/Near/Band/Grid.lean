module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Translate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window

@[expose] public section
noncomputable section

/-! A difference of readings belongs to the ray for the
difference of their tests. Its angular approximation therefore
uses one physical trace action at each grid point. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Filter MeasureTheory Real Set NonGaussian Stack
open QFTInfra.Foundation (Point)
open Critical.Rotation (Plane)
open Planar.Recovery.Plane (future space)
open Rigid.Special.Axis.Margin (slabTime slabTest)
open Rigid.Special.Axis.Reading (event)
open scoped Topology

variable {Q P : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {Δ c a s A σ δ : ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    {ψ χ : Plane → ℝ}

theorem tame_sub (hac : P.toMeasure ≪ Q.toMeasure)
    (hx : Tame P.toMeasure rate σ X) (hy : Tame P.toMeasure rate σ Y) :
    Tame P.toMeasure rate (2*σ) (X-Y : Lp ℝ 2 Q.toMeasure) := by
  have hn : Tame P.toMeasure rate σ (fun w => -Y w) := by
    have hh := hy.const_mul (show (-1:ℝ) ≠ 0 by norm_num)
    simp only [neg_one_mul] at hh
    refine ⟨hh.measurable,?_,?_⟩
    · simpa only [div_neg,neg_sq] using hh.integrable
    simpa only [div_neg,neg_sq] using hh.bound
  exact (hx.add rate_pos hn).congr (hac.ae_le (Lp.coeFn_sub X Y).symm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

include hν hS hp hQ

theorem difference (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hx : RayReading hm c ψ X) (hy : RayReading hm c χ Y) :
    RayReading hm c (ψ-χ) (X-Y) := by
  obtain ⟨_,hx',_⟩ := id hx
  obtain ⟨_,hy',_⟩ := id hy
  have hs := hx'.smooth.sub hy'.smooth
  have hc := hx'.compact.sub hy'.compact
  obtain ⟨Z,hZ⟩ := exists_ray hν hS hp hQ hm c hs hc
  have hl := (hx.limit hu hx'.smooth hx'.compact).sub (hy.limit hu hy'.smooth hy'.compact)
  have he : X-Y = Z := by
    refine tendsto_nhds_unique hl ((hZ.limit hu hs hc).congr fun n => ?_)
    rw [reading_sub]
    refine congrArg (Level.reading hu) (SchwartzMap.ext fun x => ?_)
    change slabTime n (event x).1 * (ψ (event x).2 - χ (event x).2) =
      slabTime n (event x).1 * ψ (event x).2 - slabTime n (event x).1 * χ (event x).2
    rw [mul_sub]
  rwa [he]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}
    {F G : Point 2 → ℝ}

theorem Estimate.grid (h : Estimate P hm c Δ A s σ δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 < A) (hact : Fan.Acts M J hm c)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) A G)
    (hF : Confined s F) (hG : Confined s G) (ha : 0 < a) (ha' : a ≤ 1)
    (hx : DensityReads hu (future.indicator fun x => F x * mask a x) X)
    (hy : DensityReads hu (future.indicator fun x => G x * mask a x) Y) :
    Tilt.Original M J P (tilt_preserving hν hS hp hQ) a (2*σ) (X-Y) := by
  intro ε hε
  have hd : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hl := (hx.limit hd (hf.masked a).exhaust).sub (hy.limit hd (hg.masked a).exhaust)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hl _ (half_pos hε)).exists
  have hw := (hf.masked a).window n
  have hw' := (hg.masked a).window n
  obtain ⟨U,hU⟩ := hw.rays hν hS hp hQ hm c
  obtain ⟨V,hV⟩ := hw'.rays hν hS hp hQ hm c
  have hu' := hw.quad_ray hu hν hS hp hQ hΔ hA ((hf.masked a).exhaust.le n) hU
  have hv' := hw'.quad_ray hu hν hS hp hQ hΔ hA ((hg.masked a).exhaust.le n) hV
  obtain ⟨N,hN,hN'⟩ := ((eventually_gt_atTop 0).and
    (Metric.tendsto_nhds.mp (hu'.sub hv') _ (half_pos hε))).exists
  let ht := tilt_preserving hν hS hp hQ
  refine ⟨N,fun i => U (node N i) - V (node N i),hN,fun i => ?_,fun i => ?_,?_⟩
  · refine hact (difference hν hS hp hQ hu (hU _) (hV _)) fun q hq => ?_
    have hθ := node_mem hN i.isLt.le
    exact (tsupport_sub _ _ hq).elim (hw.flatTest_inside _ hθ q) (hw'.flatTest_inside _ hθ q)
  · have h₁ := h.ray (hU (node N i)) ((hF.mul _).fits (hf.masked a) _ _)
    have h₂ := h.ray (hV (node N i)) ((hG.mul _).fits (hg.masked a) _ _)
    exact turn h.ac h.rot ht (tame_sub h.ac h₁.1 h₂.1) _
  · have he (i : Fin N) : Lp.compMeasurePreserving _ (ht (Fan.angle a i))
        (U (node N i) - V (node N i)) = Lp.compMeasurePreserving _ (ht (Fan.angle a i))
          (U (node N i)) - Lp.compMeasurePreserving _ (ht (Fan.angle a i)) (V (node N i)) :=
      map_sub (Lp.compMeasurePreservingₗᵢ ℝ _ (ht (Fan.angle a i))) _ _
    rw [Fan.quad_eq_total ht hN (hf.zero_ray hu ha ha' hU),
      Fan.quad_eq_total ht hN (hg.zero_ray hu ha ha' hV)] at hN'
    rw [norm_sub_rev,← dist_eq_norm]
    simp only [Fan.total,Fan.rotated,he,Finset.sum_sub_distrib,smul_sub]
    exact ((dist_triangle _ _ _).trans (add_le_add hN'.le hn.le)).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

/-! Subtract the mean of the full perturbation, using the same
constant after omitting early angles. The discarded part retains
its sharper scale proportional to the omitted angle. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (future space)
open Planar.Recovery.Strong.Magnetic (info)
open Level.Near.Tilt (translate_ae)

variable {Q P : FieldLaw 2} {U V X Y y : Lp ℝ 2 Q.toMeasure} {σ δ r a : ℝ}

def correction (P : FieldLaw 2) (X : Lp ℝ 2 Q.toMeasure) :=
  -(∫ w, X w ∂P.toMeasure)

theorem correct (hac : P.toMeasure ≪ Q.toMeasure)
    (hσ : 0 < σ) (hx : Tame P.toMeasure rate σ X) :
    (∫ w, Tilt.translate X (correction P X) w ∂P.toMeasure) = 0 := by
  rw [integral_congr_ae (hac.ae_le (translate_ae X (correction P X))),
    integral_add ((Tilt.square hσ hx).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul,correction,add_neg_cancel]

theorem centered_mean (hσ : 0 < σ) (hx : Tame P.toMeasure rate (π*σ) X) :
    Tame P.toMeasure rate σ (fun _ => correction P X / π) := by
  have hh := (Tilt.mean_tame (mul_pos pi_pos hσ) hx).const_mul (inv_ne_zero pi_ne_zero)
  rw [inv_mul_cancel_left₀ pi_ne_zero] at hh
  exact hh.congr (.of_forall fun _ => by unfold correction; rw [div_eq_inv_mul])

theorem centered_remainder (hac : P.toMeasure ≪ Q.toMeasure) (r : ℝ)
    (hx : Tame P.toMeasure rate σ (X-U : Lp ℝ 2 Q.toMeasure))
    (hy : Tame P.toMeasure rate σ (Y-V : Lp ℝ 2 Q.toMeasure)) :
    Tame P.toMeasure rate (2*σ)
      (⇑(Tilt.translate (X-Y) r) - ⇑(Tilt.translate (U-V) r)) := by
  refine (tame_sub hac hx hy).congr (hac.ae_le ?_)
  rw [show X-U-(Y-V) = X-Y-(U-V) by abel]
  filter_upwards [translate_ae (X-Y) r,translate_ae (U-V) r,Lp.coeFn_sub (X-Y) (U-V)]
    with w hw hw' he
  rw [he,Pi.sub_apply,Pi.sub_apply,hw,hw',add_sub_add_right_eq_sub]

theorem translated_mem (hy : Tame Q.toMeasure rate δ y) (hδ : 0 < δ)
    (hx : Tame Q.toMeasure rate σ X) (hσ : 0 < σ) (r : ℝ) :
    MemLp (fun w => exp (y w) * exp (Tilt.translate X r w)) 2 Q.toMeasure := by
  have ht := (hy.mono rate_pos hδ (le_max_left δ σ)).add rate_pos
    (hx.mono rate_pos hσ (le_max_right δ σ))
  have hp : 0 < 2*max δ σ := by positivity
  refine ((ht.exp_mem rate_pos hp).mul_const (exp r)).ae_eq ?_
  filter_upwards [translate_ae X r] with w hw
  rw [hw,exp_add,exp_add,mul_assoc]

theorem translated_future (hx : AEStronglyMeasurable[info future] (⇑X) Q.toMeasure)
    (hy : AEStronglyMeasurable[info future] (⇑Y) Q.toMeasure) (r : ℝ) :
    AEStronglyMeasurable[info future] (⇑(Tilt.translate (X-Y) r)) Q.toMeasure :=
  ((hx.sub hy).add aestronglyMeasurable_const).congr
    (((Lp.coeFn_sub X Y).symm.fun_comp (· + r)).trans (translate_ae (X-Y) r).symm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem centered_grid (h : Tilt.Original M J P ht a σ V) (hac : P.toMeasure ≪ Q.toMeasure)
    (hσ : 0 < σ) (hx : Tame P.toMeasure rate (π*σ) X)
    (hd : π*(2*σ) ≤ δ) :
    Tame P.toMeasure rate δ (Tilt.translate V (correction P X)) ∧
      Tilt.Grid M J P ht a δ (Tilt.translate V (correction P X)) := by
  have hh := h.translate hac (centered_mean hσ hx)
  obtain ⟨hv,hg⟩ := hh.transfer hac (by positivity)
  refine ⟨hv.mono rate_pos (by positivity) hd,fun ε hε => ?_⟩
  obtain ⟨N,Y,Z,U,hn,ha,hz,hb,hu,he⟩ := hg ε hε
  exact ⟨N,Y,Z,U,hn,ha,hz,fun i => (hb i).mono rate_pos (by positivity)
    ((le_mul_of_one_le_left (by positivity) (by linarith only [pi_gt_three])).trans hd),hu,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band
end

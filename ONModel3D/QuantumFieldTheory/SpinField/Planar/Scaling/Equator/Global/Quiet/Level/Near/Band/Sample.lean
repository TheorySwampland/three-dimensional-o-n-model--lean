module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Strip support persists under smooth exhaustion and sector
removal. The removed part vanishes on every later ray. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Critical.Interaction MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Critical.Rotation (Plane)
open Planar.Recovery.Plane (future)
open Level.Near.Strip (den Fits)

variable {s d A a : ℝ} {F φ : Point 2 → ℝ}

def Confined (s : ℝ) (F : Point 2 → ℝ) : Prop :=
  ∀ θ (p : Plane), leafPoint θ p ∈ future → F (leafPoint θ p) ≠ 0 → |p 1| ≤ s * den p

theorem Confined.mul (h : Confined s F) (φ : Point 2 → ℝ) :
    Confined s (fun x => F x * φ x) :=
  fun θ p hp hv => h θ p hp (left_ne_zero_of_mul hv)

theorem Confined.fits (hc : Confined s F) (h : Upper d A F) (n : ℕ) (θ : ℝ) :
    Fits d A s (leaf n (h.cut n) θ) where
  nonneg := leaf_nonneg (h.window n).window.2 n θ
  bound p := by
    have hh : p 1 * smoothTransition (n*p 1) ≤ |p 1| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)
    have hv : h.cut n (leafPoint θ p) ≤ A * Sphere.weight d (leafPoint θ p) :=
      (mul_le_of_le_one_right (h.nonneg _) (curb_le n _)).trans (h.le _)
    rw [Sphere.weight,leafPoint_radius] at hv
    exact (mul_le_mul hh hv ((h.window n).window.2 _) (abs_nonneg _)).trans_eq
      (by unfold den; ring)
  narrow p hp := by
    have hh := right_ne_zero_of_mul hp
    have hv := (h.window n).gap _ hh
    rw [Upper.cut_apply] at hh
    exact hc θ p (pos_of_mul_pos_right (one_pos.trans_le hv) n.cast_nonneg) (left_ne_zero_of_mul hh)

theorem late {θ : ℝ} (ha : 0 < a) (hθ : θ ∈ Icc (π*a) π) :
    a * cos θ ≤ sin θ := by
  have hp : 0 ≤ θ := (mul_pos pi_pos ha).le.trans hθ.1
  rcases le_total θ (π/2) with h|h
  · refine (mul_le_of_le_one_right ha.le (cos_le_one θ)).trans
      (le_trans ?_ (Real.mul_le_sin hp h))
    have h₁ := mul_le_mul_of_nonneg_left hθ.1 (show 0 ≤ 2/π by positivity)
    rw [← mul_assoc,div_mul_cancel₀ _ pi_ne_zero] at h₁
    linarith only [h₁,ha]
  exact (mul_nonpos_of_nonneg_of_nonpos ha.le (cos_nonpos_of_pi_div_two_le_of_le h
    (hθ.2.trans (le_add_of_nonneg_right (by positivity))))).trans
      (sin_nonneg_of_nonneg_of_le_pi hp hθ.2)

theorem remainder (h : Upper d A F) (a : ℝ) :
    Upper d A (fun x => F x * (1-mask a x)) :=
  h.mul (contDiffOn_const.sub (mask_smooth a)) (fun _ => sub_nonneg.mpr (mask_le _ _))
    (fun _ => sub_le_self _ (mask_nonneg _ _))

theorem zero_late (h : Upper d A F) (ha : 0 < a) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Icc (π*a) π) (p : Plane) :
    leaf n ((remainder h a).cut n) θ p = 0 := by
  by_contra hn
  have hg := ((remainder h a).window n).gap
  have hp := leaf_support hg (θ := θ) ⟨(mul_pos pi_pos ha).le.trans hθ.1,hθ.2⟩ hn
  have hh := right_ne_zero_of_mul hn
  have hf : leafPoint θ p ∈ future :=
    pos_of_mul_pos_right (one_pos.trans_le (hg _ hh)) n.cast_nonneg
  have he : a * leafPoint θ p 2 ≤ leafPoint θ p 0 := by
    rw [leafPoint_zero,leafPoint_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (late ha hθ)
      (pos_of_mul_pos_right (one_pos.trans_le hp) n.cast_nonneg).le
  rw [Upper.cut_apply,mask_one hf he,sub_self,mul_zero,zero_mul] at hh
  exact hh rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

/-! Uniform estimates for a full confined perturbation and for
the part omitted by an angular mask. The two laws are used on
the same sequence of smooth compact approximants. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Filter MeasureTheory Set Real NonGaussian
open QFTInfra.Foundation (Point)
open Critical.Rotation (Plane)
open Planar.Recovery.Plane (future)
open Level.Near.Strip (Fits)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q P : FieldLaw 2} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {c Δ A s σ δ a : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {F : Point 2 → ℝ} {X V : Lp ℝ 2 Q.toMeasure}

structure Estimate (P : FieldLaw 2) (hm : RepresentsMoments Q m)
    (c Δ A s σ δ : ℝ) : Prop where
  ac : P.toMeasure ≪ Q.toMeasure
  rot : ∀ θ, MeasurePreserving (tiltField θ) P.toMeasure P.toMeasure
  ray : ∀ {ψ : Plane → ℝ} {Y : Lp ℝ 2 Q.toMeasure},
    RayReading hm c ψ Y → Fits (3-Δ) A s ψ → Tame P.toMeasure rate σ Y ∧ ‖Y‖ ≤ δ

theorem turn (hac : P.toMeasure ≪ Q.toMeasure)
    (hrot : ∀ θ, MeasurePreserving (tiltField θ) P.toMeasure P.toMeasure)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hx : Tame P.toMeasure rate σ X) (θ : ℝ) :
    Tame P.toMeasure rate σ (Lp.compMeasurePreserving _ (ht θ) X) :=
  (hx.comp (hrot θ)).congr (hac.ae_le (Lp.coeFn_compMeasurePreserving X (ht θ)).symm)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 < A)
    (h : Estimate P hm c Δ A s σ δ)

include hν hS hp hQ hΔ hA h

theorem Estimate.window (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hf : Upper (3-Δ) A F) (hc : Confined s F) (n : ℕ) :
    ∃ G : ℝ → Lp ℝ 2 Q.toMeasure, Continuous G ∧
      (∫ θ in 0..π, G θ) = Level.reading hu (hf.cut n) ∧
      (∀ θ, Tame P.toMeasure rate σ (G θ)) ∧ (∀ θ, ‖G θ‖ ≤ δ) ∧
      (∀ θ, (∀ p, leaf n (hf.cut n) θ p = 0) → G θ = 0) := by
  have hw := hf.window n
  obtain ⟨Y,hY⟩ := hw.rays hν hS hp hQ hm c
  have hb := hf.exhaust.le n
  have he (θ) := h.ray (hY θ) (hc.fits hf n θ)
  let ht := tilt_preserving hν hS hp hQ
  let G : ℝ → Lp ℝ 2 Q.toMeasure := fun θ => Lp.compMeasurePreserving _ (ht θ) (Y θ)
  have hct := (tilt_real_joint ht).comp ((hw.continuous_ray hu hΔ hb hY).prodMk continuous_id)
  have hnorm (θ) : ‖G θ‖ = ‖Y θ‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ (ht θ)).norm_map (Y θ)
  refine ⟨G,hct,hw.integral_ray hu hν hS hp hQ hΔ hA hb hY,
    fun θ => turn h.ac h.rot ht (he θ).1 θ,fun θ => (hnorm θ).trans_le (he θ).2,?_⟩
  intro θ hh
  exact norm_eq_zero.mp ((hnorm θ).trans (norm_eq_zero.mpr ((hY θ).zero hu hh)))

theorem Estimate.full (hf : Upper (3-Δ) A F) (hc : Confined s F)
    (hx : DensityReads hu (future.indicator F) X) :
    Tame P.toMeasure rate (π*σ) X ∧ ‖X‖ ≤ δ*π := by
  have hl := hx.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ hf.exhaust
  have hh (n : ℕ) : Tame P.toMeasure rate (π*σ) (Level.reading hu (hf.cut n)) ∧
      ‖Level.reading hu (hf.cut n)‖ ≤ δ*π := by
    obtain ⟨G,hG,he,ht,hb,_⟩ := h.window hν hS hp hQ hΔ hA hu hf hc n
    rw [← he]
    refine ⟨average_full h.ac hG ht,?_⟩
    simpa only [sub_zero,abs_of_pos pi_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
        (f := G) fun θ _ => hb θ)
  exact ⟨(closed h.ac _).mem_of_tendsto hl (.of_forall fun n => (hh n).1),
    le_of_tendsto hl.norm (.of_forall fun n => (hh n).2)⟩

theorem Estimate.sector (hf : Upper (3-Δ) A F) (hc : Confined s F)
    (hx : DensityReads hu (future.indicator F) X) (ha : 0 < a) (ha' : a ≤ 1)
    (hv : DensityReads hu (future.indicator fun x => F x * mask a x) V) :
    Tame P.toMeasure rate (π*a*σ) (X-V : Lp ℝ 2 Q.toMeasure) := by
  have hd : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hw := hx.split hd hf (mask_smooth a) (mask_nonneg a) (mask_le a) hv
  refine (closed h.ac _).mem_of_tendsto (hw.limit hd (remainder hf a).exhaust) (.of_forall fun n => ?_)
  obtain ⟨G,hG,he,ht,_,hz⟩ :=
    h.window hν hS hp hQ hΔ hA hu (remainder hf a) (hc.mul _) n
  rw [← he]
  exact average h.ac hG ht (mul_pos pi_pos ha) (mul_le_of_le_one_right pi_pos.le ha')
    fun θ hθ => hz θ (zero_late hf ha n θ hθ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band
end

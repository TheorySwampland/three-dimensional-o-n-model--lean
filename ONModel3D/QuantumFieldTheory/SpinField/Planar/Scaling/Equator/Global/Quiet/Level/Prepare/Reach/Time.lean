module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import Mathlib.Tactic.Ring

/-! Plane traces are continuous under translation in time, by their
two-point pairing. They are therefore measurable on any side containing
arbitrarily close parallel copies with a margin around each copy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (space stationary)
open Recovery.Plane.Embedding (pull)
open Recovery.Strong.Magnetic (info info_le)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Reading (event)
open Rigid.Special.Axis.Transfer (planePair planePair_continuous)
open Selection.Letter.Packet.Field.Annulus (move move_zero move_info)
open scoped Topology ContDiff InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ : Plane → ℝ} {X : Field 2 → ℝ}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hp hQ in
theorem trace_time {a : ℕ → Spacing} {z : Spacing → Spacing}
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hm : RepresentsMoments Q M) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {Y : space Q}
    (hY : Tendsto (fun n => fieldLeg hm (slabTest n hs hc)) atTop (𝓝 Y.val)) :
    Tendsto (fun s : ℝ => pull (stationary hν hS ha hl (Pi.single 0 s)) Y.val) (𝓝 0) (𝓝 Y.val) := by
  let V (s : ℝ) := pull (stationary hν hS ha hl (Pi.single 0 s)) Y.val
  have h₀ : V 0 = Y.val := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (stationary hν hS ha hl (Pi.single 0 (0:ℝ)))).trans ?_
    exact .of_forall fun w => by simp only [Function.comp_apply,Pi.single_zero,move_zero]
  have he (s : ℝ) : dist (V s) Y.val ^ 2 =
      ‖Y.val‖^2 - 2 * planePair Q ψ ψ s + ‖Y.val‖^2 := by
    rw [dist_comm,dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
    have hi : ⟪Y.val,V s⟫_ℂ = (planePair Q ψ ψ s : ℂ) :=
      slab_trace_timeShift_pair hν hS ha hl hp hQ hm hs hc hs hc hY hY s
    rw [hi,show ‖V s‖ = ‖Y.val‖ from LinearIsometry.norm_map _ _]
    rfl
  have hcont : Continuous (fun s => ‖Y.val‖^2 - 2 * planePair Q ψ ψ s + ‖Y.val‖^2) :=
    (continuous_const.sub (continuous_const.mul
      (planePair_continuous hν hS hp hQ hs.continuous hs.continuous hc hc))).add continuous_const
  have ht : Tendsto (fun s => dist (V s) Y.val ^ 2) (𝓝 0) (𝓝 0) := by
    have ht := hcont.tendsto (0:ℝ)
    simp only [← he,h₀,dist_self,zero_pow two_ne_zero] at ht
    exact ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg,Real.sqrt_zero] using ht.sqrt

include hν hS hp hQ in
theorem SlabReading.on_side (b : SlabReading hm ψ X) {D : Set (Point 2)}
    {d : ℝ} (hs : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Point 2, |y 0 - d*s| < ε → (event y).2 ∈ tsupport ψ → y ∈ D) :
    AEStronglyMeasurable[info D] X Q.toMeasure := by
  obtain ⟨Y,hY,hx⟩ := b.limit
  obtain ⟨a,ha,hl⟩ := id hQ
  let V (s : ℝ) := pull (stationary hν hS ha hl (Pi.single 0 (d*s)))
  have ht : Tendsto (fun s => V s Y.val) (𝓝[>] 0) (𝓝 Y.val) := by
    have h := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul d
    rw [mul_zero] at h
    exact (trace_time hν hS hp hQ ha hl hm b.smooth b.compact hY).comp h
  have hmY : AEStronglyMeasurable[info D] (⇑Y.val) Q.toMeasure := by
    refine (isClosed_aestronglyMeasurable (info_le D)).mem_of_tendsto ht ?_
    filter_upwards [hs] with s hs'
    obtain ⟨ε,hε,hD⟩ := hs'
    refine (isClosed_aestronglyMeasurable (info_le D)).mem_of_tendsto
      (((V s).continuous.tendsto _).comp hY) ?_
    filter_upwards [slabTest_support b.smooth b.compact ε hε] with n hn
    let F := slabTest n b.smooth b.compact
    have hI := move_info (Pi.single 0 (d*s)) (U := tsupport ⇑F) (V := D) (fun y hy => by
      have h := hn hy
      refine hD y ?_ ?_
      · have hz : (y - Pi.single 0 (d*s) : Point 2) 0 ∈ Metric.ball (0:ℝ) ε := h.1
        simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,Pi.sub_apply,Pi.single_eq_same] using hz
      · have he : (event (y - Pi.single 0 (d*s) : Point 2)).2 = (event y).2 := by
          ext i
          change (y - Pi.single 0 (d*s) : Point 2) i.succ = y i.succ
          simp
        exact he ▸ h.2)
    obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp
      (fieldLeg_mem_lpMeas hm (slabTest_compact n b.smooth b.compact) (Subset.refl _))
    have hm' := stationary hν hS ha hl (Pi.single 0 (d*s))
    exact ⟨_,hg.comp_measurable hI,(Lp.coeFn_compMeasurePreserving _ hm').trans
      (hm'.quasiMeasurePreserving.ae_eq_comp he)⟩
  refine (Complex.continuous_re.comp_aestronglyMeasurable hmY).congr ?_
  filter_upwards [hx] with w hw
  exact (congrArg Complex.re hw).trans (Complex.ofReal_re _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

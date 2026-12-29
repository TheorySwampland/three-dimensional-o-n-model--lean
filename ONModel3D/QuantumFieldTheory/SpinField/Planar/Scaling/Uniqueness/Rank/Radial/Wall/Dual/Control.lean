module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Radial

/-! The ratio of genuine heat-bond norms bounds the limiting functional
on all square-integrable exterior rows in the radial reflection norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual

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

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (Positive)
open Thermal.Bond (D direction width)
open Barrier.Compact (StrongOn)

variable {R : Row} {s : Spacing} {x y v : Magnetic Q} {B : ℝ} {l : Filter ℕ}

theorem shell_norm (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hs : s.val ≤ 1) (hr : R.inside) (hx : R.square Q)
    (hy : RealizesRow (remote Δ R) y)
    (hz : AEStronglyMeasurable[info (layer s)] x Q.toMeasure) :
    |⟪x,y⟫_ℝ| ≤ ‖x‖ * Real.sqrt (size Q Δ s R) := by
  let E := {z : Magnetic Q | |⟪z,y⟫_ℝ| ≤ ‖z‖ * Real.sqrt (size Q Δ s R)}
  have he : IsClosed E := isClosed_le (continuous_id.inner continuous_const).abs
    (continuous_norm.mul continuous_const)
  suffices x ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨T,z,ht,hw,hh⟩ := approximate_row hz hε
  refine ⟨z,?_,hh⟩
  have h₁ := reflects hp hc hs hr ht hx hw.square
  rw [← hw.inner hy,← hw.inner hw,real_inner_self_eq_norm_sq] at h₁
  have hn : 0 ≤ size Q Δ s R :=
    hp.nonneg hc (hr.shrink Δ hs) (hx.move hc hr.good.compact s 0)
  change |⟪z,y⟫_ℝ| ≤ ‖z‖ * Real.sqrt (size Q Δ s R)
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs,mul_pow,Real.sq_sqrt hn]

theorem box_norm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hs : s.val ≤ 1) (hr : R.inside) (hx : R.square Q)
    (hy : RealizesRow (remote Δ R) y) :
    ‖restrict (cube s) y‖ ≤ Real.sqrt (size Q Δ s R) := by
  let z := restrict (cube s) y
  let w := restrict (layer s) z
  have hz := restrict_measurable (cube s) y
  have hw := restrict_measurable (layer s) z
  have he : ⟪w,y⟫_ℝ = ⟪z,y⟫_ℝ :=
    (separates hν hS hf h hs).pairing hz (hy.measurable (remote_out hr Δ))
  have he' : ⟪z,z⟫_ℝ = ⟪y,z⟫_ℝ := inner_condExpL2_eq_inner_fun (info_le (cube s)) y z hz
  have hn : ‖w‖ ≤ ‖z‖ := norm_condExpL2_le (𝕜 := ℝ) (info_le (layer s)) z
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with hz₀ | hz₀
  · exact hz₀.ge.trans (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_left _ hz₀
  rw [← sq,← real_inner_self_eq_norm_sq,he',real_inner_comm,← he]
  exact (le_abs_self _).trans ((shell_norm hp hc hs hr hx hy hw).trans
    (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)))

theorem exterior_limit [l.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hk : l ≤ atTop)
    (hv : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v)
    (hs : s.val ≤ 1)
    (hb : ∀ᶠ i in l, D ν (width (s.val/8) (u i)) / D ν (width 1 (u i)) ≤ B)
    (hy : AEStronglyMeasurable[info exterior] y Q.toMeasure) :
    |⟪v,y⟫_ℝ| ≤ B * ‖restrict (cube s) y‖ := by
  let E := {z : Magnetic Q | |⟪v,z⟫_ℝ| ≤ B * ‖restrict (cube s) z‖}
  have hc : Continuous (fun z : Magnetic Q => restrict (cube s) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (cube s))).continuous
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id).abs
    (continuous_const.mul hc.norm)
  suffices y ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hf'⟩ := approximate hy hε
  refine ⟨probe Q F,?_,hf'⟩
  refine limit hν hS hf h hk hv (div_pos s.property (by norm_num))
    (by linarith only [hs]) hb hF ?_
  obtain ⟨Z,P,hP⟩ := hF
  intro ω η hh
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply hh i.val.val
  intro x hlow
  by_contra hn
  exact hlow.not_gt (i.val.property.2 (subset_tsupport _ hn))

theorem control [l.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hk : l ≤ atTop)
    (hv : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v)
    (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hs : s.val ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ᶠ i in l, D ν (width (s.val/8) (u i)) / D ν (width 1 (u i)) ≤ B)
    (hr : R.inside) (hx : R.square Q) (hy : RealizesRow (remote Δ R) y) :
    |⟪v,y⟫_ℝ| ≤ B * Real.sqrt (size Q Δ s R) :=
  (exterior_limit hν hS hf h hk hv hs hb (hy.measurable (remote_out hr Δ))).trans
    (mul_le_mul_of_nonneg_left (box_norm hν hS hf h hp hc hs hr hx hy) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end

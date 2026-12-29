module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable.Bound
import Mathlib.Tactic.FieldSimp

/-! Apply the power record only after the varying support is inside the
smaller wall. The resulting estimate extends to the exterior by density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b : ℝ}

open Planar.Recovery
open Planar.Recovery.Strong.Exterior (Cylinder)
open Thermal.Bond (probe Vector read)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {Y : Thermal.Bond.Test}

open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Thermal.Bond (width radius_sample box_subset_ball)
open Barrier.Compact (StrongOn from_strong)
open Barrier.Compact.Variable (Active source)
open History.Moment (DX)
open StatisticalMechanics

variable {r : ℕ → ℕ} {X : ℕ → Bond.Observable} {ρ K M a B : ℝ} {n m : ℕ}
    {p : Ultrafilter ℕ} {v : Magnetic Q}


theorem relative
    (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop) (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    (hp : 0 < a) (hu : a ≤ 1) :
    ∀ᶠ i in p, DX ν (X i) (width a (u i)) / DX ν (X i) (width 1 (u i)) ≤ M * a^(-ρ) := by
  filter_upwards [ha,room hm ht hp] with i hi hi'
  have hd := hi.pos hK hM hi'.1
  let R := width 1 (u i)
  have hq : 0 < (r i:ℝ) := Nat.cast_pos.mpr hi'.1
  have h₁ : (r i:ℝ) ≤ width a (u i) := by linarith only [hi'.2,hq]
  have h₂ : width a (u i) ≤ R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
      (by norm_num)
  have hR := hq.trans_le (h₁.trans h₂)
  have hx := hi.retain _ h₁ h₂
  have he : width a (u i) = a * R := by unfold R width; ring
  rw [he,Real.mul_rpow hp.le hR.le] at hx
  rw [div_le_iff₀ hd,Real.rpow_neg hp.le,he]
  have h₃ := Real.rpow_pos_of_pos hp ρ
  have h₄ := Real.rpow_pos_of_pos hR ρ
  field_simp
  exact le_of_mul_le_mul_right (by linarith only [hx]) h₄

theorem exterior_bound {s : Spacing} {y : Magnetic Q}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i))
    (hv : StrongOn hS f h.pos p (fun i => source ν (u i) (X i)) v)
    (hs : s.val ≤ 1)
    (hy : AEStronglyMeasurable[info exterior] y Q.toMeasure) :
    |⟪v,y⟫_ℝ| ≤ M * (s.val/8)^(-ρ) * ‖restrict (cube s) y‖ := by
  let E := {z : Magnetic Q | |⟪v,z⟫_ℝ| ≤ M * (s.val/8)^(-ρ) * ‖restrict (cube s) z‖}
  have hc : Continuous (fun z : Magnetic Q => restrict (cube s) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (cube s))).continuous
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id).abs
    (continuous_const.mul hc.norm)
  suffices y ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hf'⟩ := approximate hy hε
  refine ⟨probe Q F,?_,hf'⟩
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  have hu : s.val/8 ≤ 1 := by linarith only [hs]
  have ho : Outside (1/4) F := by
    obtain ⟨Z,P,hP⟩ := hF
    intro ω η hh
    rw [hP]
    refine congrArg P (funext fun i => ?_)
    apply hh i.val.val
    intro x hlow
    by_contra hn
    exact hlow.not_gt (i.val.property.2 (subset_tsupport _ hn))
  have hq := box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Separation.Transfer.rectangular 0 (half_pos hp)) hF
  have hy := from_strong hk (Thermal.Bond.strong_read hS f h.pos ν Q F)
  refine le_of_tendsto_of_tendsto (hv.inner h.limit.1 hk hy).abs
    ((hq.mono_left hk).const_mul (M * (s.val/8)^(-ρ))) ?_
  filter_upwards [ha,room hm ht hp,relative hK hM ht hm ha hp hu] with i hi hj hd
  have hr : 1 ≤ (r i:ℝ) := by exact_mod_cast hj.1
  have hg : 2 ≤ width (s.val/8) (u i) := by linarith only [hr,hj.2]
  exact (through hν hS f (h.pos i) hg hu hi.localize hj.2 (hi.pos hK hM hj.1) ho).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable
end

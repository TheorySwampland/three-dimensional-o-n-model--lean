module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition

/-! Every square-integrable regional reading has approximants among
bounded continuous cylinders in the same region. In particular the
conditional prediction on a thin annulus is an exterior observation
at its inner radius. -/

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

open Planar.Recovery.Strong.Exterior (Cylinder dense)
open Thermal.Bond (probe)
open scoped BoundedContinuousFunction

variable {U : Set (Point 2)} {v : Magnetic Q} {ε : ℝ}

theorem approximate (hv : AEStronglyMeasurable[info U] v Q.toMeasure) (he : 0 < ε) :
    ∃ F : Thermal.Bond.Test, Cylinder U F ∧ dist v (probe Q F) < ε := by
  have hh := (Lp.memLp v).ae_eq hv.ae_eq_mk
  obtain ⟨Y,hY,hy⟩ := dense Q hv.stronglyMeasurable_mk.measurable hh (sq_pos_of_pos he)
  obtain ⟨C,_,hC⟩ := hY.bounded
  let F := BoundedContinuousFunction.ofNormedAddCommGroup Y hY.continuous C hC
  refine ⟨F,hY,?_⟩
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_eq_of_lt ?_ hy)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v (probe Q F),hv.ae_eq_mk,
    BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F] with ω hω hv' hF
  rw [hω,Pi.sub_apply,probe,hv',hF,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rfl

theorem region_mem (hr : ∀ x ∈ U, r < radius x)
    (hv : AEStronglyMeasurable[info U] v Q.toMeasure) : v ∈ Outer.space Q r := by
  suffices v ∈ closure (Outer.space Q r : Set (Magnetic Q)) by
    rwa [(Outer.closed Q r).closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨F,hF,hh⟩ := approximate hv he
  refine ⟨_,Outer.mem ?_,hh⟩
  obtain ⟨s,P,hP⟩ := hF
  intro ω η h
  rw [hP]
  refine congrArg P (funext fun i => ?_)
  apply h i.val.val
  intro x hx
  by_contra hn
  exact (hr x (i.val.property.2 (subset_tsupport _ hn))).not_ge hx

def restrict (U : Set (Point 2)) (v : Magnetic Q) : Magnetic Q :=
  condExpL2 ℝ ℝ (info_le U) v

theorem restrict_measurable (U : Set (Point 2)) (v : Magnetic Q) :
    AEStronglyMeasurable[info U] (restrict U v) Q.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℝ ℝ (info_le U) v).property

theorem restrict_le {B : ℝ} (hr : ∀ x ∈ U, r < radius x)
    (h : Tested v r B) (hb : 0 ≤ B) : ‖restrict U v‖ ≤ B := by
  let z := restrict U v
  have hz := restrict_measurable U v
  have hm := region_mem hr hz
  have he : ⟪z,z⟫_ℝ = ⟪v,z⟫_ℝ := inner_condExpL2_eq_inner_fun (info_le U) v z hz
  have hs := Outer.test h hm
  rw [← he,real_inner_self_eq_norm_sq] at hs
  rcases (norm_nonneg z).eq_or_lt with h₀|h₀
  · exact h₀.ge.trans hb
  exact le_of_mul_le_mul_right (by rwa [← sq]) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end

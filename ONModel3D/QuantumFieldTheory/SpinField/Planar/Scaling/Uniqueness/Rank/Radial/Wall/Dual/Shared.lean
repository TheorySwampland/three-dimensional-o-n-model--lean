module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Shell

/-! A bounded response through an inner box forces an exterior state to
belong to the common magnetic record of the two sides of the sphere. -/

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

variable {x y v : Magnetic Q} {s : Spacing} {B : ℝ}

theorem left (hy : AEStronglyMeasurable[info U] y Q.toMeasure) :
    ⟪restrict U x,y⟫_ℝ = ⟪x,y⟫_ℝ :=
  inner_condExpL2_eq_inner_fun (info_le _) _ _ hy

theorem right (hy : AEStronglyMeasurable[info U] y Q.toMeasure) :
    ⟪y,restrict U x⟫_ℝ = ⟪y,x⟫_ℝ :=
  (real_inner_comm ..).trans ((left hy).trans (real_inner_comm ..))

theorem shared (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hv : AEStronglyMeasurable[info exterior] v Q.toMeasure) (ht : s.val ≤ 1)
    (hb : ∀ z : Magnetic Q, AEStronglyMeasurable[info exterior] z Q.toMeasure →
      |⟪v,z⟫_ℝ| ≤ B * ‖restrict (cube s) z‖) :
    AEStronglyMeasurable[info interior] v Q.toMeasure := by
  let a := restrict interior v
  let x := v-a
  let y := restrict exterior x
  let z := restrict (cube s) y
  have ha := restrict_measurable interior v
  have hy := restrict_measurable exterior x
  have hz : AEStronglyMeasurable[info core] z Q.toMeasure := by
    refine (restrict_measurable (cube s) y).mono (info_mono ?_)
    intro t hh
    rw [cube,Metric.mem_ball,dist_zero_right] at hh
    exact (Collision.Ring.radius_le_two_norm t).trans (by linarith only [hh,ht])
  obtain ⟨hi,he⟩ := shell hν hS hf h hs hz hy
  have hx (w : Magnetic Q) (hw : AEStronglyMeasurable[info interior] w Q.toMeasure) :
      ⟪w,x⟫_ℝ = 0 := by
    rw [show x = v-restrict interior v from rfl,inner_sub_right,right hw,sub_self]
  have h₀ : z = 0 := by
    have he' : ⟪Collar.project 1 z,y⟫_ℝ = ⟪Collar.project 1 z,x⟫_ℝ :=
      right (exterior_prediction (Collar.germ _ _))
    have hzz : ⟪z,z⟫_ℝ = ⟪z,y⟫_ℝ := right (restrict_measurable (cube s) y)
    exact inner_self_eq_zero.mp (hzz.trans (he.symm.trans (he'.trans (hx _ hi))))
  have hm : |⟪v,y⟫_ℝ| ≤ B * ‖z‖ := hb _ hy
  rw [h₀,norm_zero,mul_zero] at hm
  have hvx : ⟪v,x⟫_ℝ = 0 := (right hv).symm.trans (abs_nonpos_iff.mp hm)
  have heq : v = a := by
    have hh : ⟪x,x⟫_ℝ = 0 :=
      (inner_sub_left v a x).trans (by rw [hvx,hx a ha,sub_zero])
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  rwa [heq]

open Thermal.Bond (D direction width)
open Barrier.Compact (StrongOn)

theorem inside {l : Filter ℕ} [l.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : l ≤ atTop)
    (hs : Scales Q Δ)
    (hv : StrongOn hS f h.pos l (fun i => direction ν (width 1 (u i)) 0) v)
    (ho : Germ 1 v) (ht : s.val ≤ 1)
    (hb : ∀ᶠ i in l, D ν (width (s.val/8) (u i)) / D ν (width 1 (u i)) ≤ B) :
    AEStronglyMeasurable[info interior] v Q.toMeasure :=
  shared hν hS hf h hs (exterior_prediction ho) ht fun _ hY =>
    exterior_limit hν hS hf h hk hv ht hb hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual
end

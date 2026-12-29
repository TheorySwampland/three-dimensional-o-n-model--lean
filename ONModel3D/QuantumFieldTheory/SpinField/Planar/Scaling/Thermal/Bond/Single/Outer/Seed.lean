module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump

/-! Two disjoint compact positive tests in a common small open shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation


theorem seed_range {x : Point 2} {r : ℝ} (hr : 0 ≤ r)
    (hx : bump r x ≠ 0) :
    r - 1/256 ≤ ‖x‖ ∧ radius x ≤ r + 2/256 := by
  refine ⟨(bump_range hr (subset_closure hx)).1,?_⟩
  have hh := Metric.mem_closedBall.mp (closure_minimal
    (bump_at r).support Metric.isClosed_closedBall (subset_closure hx))
  rw [dist_eq_norm] at hh
  have he : radius (location r) = r := by
    simp [location,radius,Pi.single_apply,Real.sqrt_sq hr]
  have hd : radius (x - location r) ≤ 2 * ‖x - location r‖ :=
    Collision.Ring.radius_le_two_norm _
  linarith only [hh,he,hd,Stress.Fixed.Shell.Plane.radius_sub x (location r)]

def seed : Infrared.Dipole := (bump (8/256),bump (11/256))

theorem seed_windows : Windows Infrared.Correlation.outer seed := by
  have hzero {x : Point 2} (hx : 1/16 < ‖x‖ ∨ x = 0) {r : ℝ} (hr : 0 ≤ r)
      (hr' : 1/256 < r) (hu : r + 1/256 ≤ 1/16) : bump r x = 0 := by
    by_contra hh
    obtain ⟨hl,hh'⟩ := bump_range hr (x := x) (subset_closure hh)
    rcases hx with ha|rfl
    · exact ha.not_ge (hh'.trans hu)
    rw [norm_zero] at hl
    linarith only [hl,hr']
  refine ⟨windows.outer,windows.far,active (by norm_num) (by norm_num),?_,?_⟩
  · intro x hx
    exact ⟨hzero (Or.inl hx) (by norm_num) (by norm_num) (by norm_num),
      hzero (Or.inl hx) (by norm_num) (by norm_num) (by norm_num)⟩
  exact ⟨hzero (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num),
    hzero (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)⟩

theorem seed_support (Q : FieldLaw 2) (hg : Dose.Leg.Geometry K Δ) (e : ℝ) :
    (calibratedPulse Q hg e seed).supported (27/256) := by
  have hb {x : Point 2} (h : radius x ∉ Set.Ioo ((27/256)/4) ((27/256)/2))
      {r : ℝ} (hl : 8/256 ≤ r) (hu : r ≤ 11/256) : bump r x = 0 := by
    by_contra hn
    obtain ⟨hm,hk⟩ := seed_range (by linarith only [hl]) hn
    apply h
    refine ⟨?_,by linarith only [hk,hu]⟩
    have hr : ‖x‖ ≤ radius x := (Collision.norm_le_radius x).trans_eq (interaction_radius x)
    linarith only [hl,hr,hm]
  intro x hx
  change bump (8/256) x = 0 ∧ bump (11/256) x = 0
  exact ⟨hb hx le_rfl (by norm_num),hb hx (by norm_num) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end

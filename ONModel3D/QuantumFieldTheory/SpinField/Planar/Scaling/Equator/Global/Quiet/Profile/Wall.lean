module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Embed
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Attenuation for a sensor concentrated at a few sites. The spin at a
site is first replaced by its prediction from the wall of a small box,
which is bounded by the aligned magnetization of that box. The shells
act on this bounded prediction, so the local norm of the sensor does
not enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Scaling.Thermal.Dose (arm arm_translate)
open FixedCenter.Large.Plane (re_points im_points)
open Sphere
open Sphere.Barrier (Shell.weight)
open Sphere.Barrier (Spin.probe)
open Sphere.Barrier.Shell (inside loss loss_nonneg Stock)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Ω : Finset Site}
    {R s n : ℕ} {x : Site} {K k δ c : ℝ}

/-- The transverse coordinate at a single site. -/
def sine (x : Site) : C(Pattern 2 {x},ℝ) :=
  ⟨fun η => (η ⟨x,Finset.mem_singleton_self x⟩).val 1, by
    simpa only [Function.comp_def,Harmonic.Magnetic.im_point] using
      XY.continuous_im.comp (XY.point.continuous.comp
        (continuous_apply (⟨x,Finset.mem_singleton_self x⟩ : ↥({x} : Finset Site))))⟩

/-- Its prediction from outside the box of width s around the site. -/
def wall (s : ℕ) (x : Site) : C(SpinConfiguration 2,ℝ) :=
  ⟨resample betaChi (move x (box s)) (observe (sine x)),continuous_resample _ _ _⟩

private theorem centre (s : ℕ) (x : Site) : x ∈ move x (box s) := by
  simpa using (mem_move x 0).mpr (show (0 : Site) ∈ box s from Critical.mem_box_norm.mpr (by simp))

theorem wall_le (s : ℕ) (x : Site) (σ : SpinConfiguration 2) :
    |wall s x σ| ≤ arm betaChi (box s) 0 := by
  rw [← arm_translate betaChi (box s) x]
  change |resample betaChi (move x (box s)) (observe (sine x)) σ| ≤ _
  rw [← integral_updateLaw]
  exact Shell.Arm.single (centre s x) 1 σ

theorem neighborhood_wall (hx : x ∈ box s) (hR : 2*s+1 ≤ R) :
    neighborhood (move x (box s)) ⊆ box R :=
  (XY.Current.Packing.neighborhood_move_subset x (box s)).trans
    ((Finset.map_subset_map.mpr (Critical.Activation.neighborhood_box s)).trans
      (Shell.Arm.move_subset hx (by omega)))

theorem wall_depends (s : ℕ) (x : Site) :
    DependsOn (wall s x) (neighborhood (move x (box s)) : Set Site) := by
  have h := Stiffness.Window.dependsOn_resample betaChi
    (Finset.singleton_subset_iff.mpr (centre s x)) (sine x)
  exact h.mono (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem wall_supported (hx : x ∈ box s) (hR : 2*s+1 ≤ R) :
    Supported (inside Ω R) (sample Ω (wall s x)) := by
  intro z w h
  refine wall_depends s x fun y hy => ?_
  unfold fillRegion
  split
  · next hm =>
      exact congrArg XY.point.symm (h ⟨y,hm⟩ (mem_region.mpr (neighborhood_wall hx hR hy)))
  · rfl

/-- The outer reading together with the field, as a function of all spins. -/
private def outer (a : Site → ℝ) (g : ↥Ω → ℝ) : C(SpinConfiguration 2,ℝ) :=
  ⟨fun σ => (∑ j : ↥Ω, g j * observe (sine j.val) σ) *
      Real.exp (∑ j : ↥Ω, a j.val * Screen.Dose.coord j.val σ),
    (continuous_finsetSum _ fun j _ => continuous_const.mul (observe (sine j.val)).continuous).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (Screen.Dose.coord j.val).continuous).rexp⟩

private theorem sample_sine (i : ↥Ω) (z : ↥Ω → Circle) :
    sample Ω (observe (sine i.val)) z = XY.im (z i) := by
  obtain ⟨η,rfl⟩ := (XY.points ↥Ω).surjective z
  rw [im_points]
  change (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm (XY.points ↥Ω η)) i.val).val 1 = _
  rw [Homeomorph.symm_apply_apply,fillRegion,dite_eq_left i.property]

private theorem sample_outer (a : Site → ℝ) (g : ↥Ω → ℝ) :
    sample Ω (outer a g) = Spin.probe g * Pressure.field a := by
  funext z
  change (∑ j : ↥Ω, g j * sample Ω (observe (sine j.val)) z) *
    Real.exp (∑ j : ↥Ω, a j.val * sample Ω (Screen.Dose.coord j.val) z) = _
  simp only [sample_sine,Screen.Dose.coord_sample]
  rfl

private theorem outer_fill {D : Finset Site} {a : Site → ℝ} {g : ↥Ω → ℝ}
    (ha : ∀ y ∈ D, a y = 0) (hg : ∀ j : ↥Ω, j.val ∈ D → g j = 0)
    (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    outer a g (fillRegion D σ η) = outer a g σ := by
  refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun j _ => ?_)
    (congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_))
  · by_cases hj : j.val ∈ D
    · rw [hg j hj,zero_mul,zero_mul]
    · exact congrArg (fun t : Spin 2 => g j * t.val 1) (dite_eq_right hj)
  · by_cases hj : j.val ∈ D
    · rw [ha _ hj,zero_mul,zero_mul]
    · exact congrArg (fun t : Spin 2 => a j.val * t.val 0) (dite_eq_right hj)

theorem wall_average (o i : ↥Ω) {a : Site → ℝ} {g : ↥Ω → ℝ}
    (hΩ : neighborhood (move i.val (box s)) ⊆ Ω)
    (ha : ∀ y ∈ move i.val (box s), a y = 0)
    (hg : ∀ j : ↥Ω, j.val ∈ move i.val (box s) → g j = 0) :
    Twist.average (Shell.weight o Ω a) (sample Ω (wall s i.val) * Spin.probe g) =
      Twist.average (Shell.weight o Ω a) ((fun z => XY.im (z i)) * Spin.probe g) := by
  have hf := Sphere.Barrier.Shell.ferro o Ω (le_refl (0 : Site → ℝ))
  have hw : induced betaChi o Ω = Shell.weight o Ω (0 : Site → ℝ) := by
    funext z
    simp [Shell.weight,Pressure.field]
  have hd (F : C(SpinConfiguration 2,ℝ)) (h : DependsOn F (Ω : Set Site)) :
      Twist.average (induced betaChi o Ω) (sample Ω F * Spin.probe g * Pressure.field a) =
        ∫ σ, (F * outer a g) σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure := by
    rw [← average_induced betaChi o (Finset.Subset.refl Ω) (F * outer a g).continuous]
    · congr 1
      rw [mul_assoc,← sample_outer]
      rfl
    · intro σ τ he
      refine congrArg₂ (· * ·) (h he) (congrArg₂ (· * ·) (Finset.sum_congr rfl fun j _ => ?_)
        (congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_)))
      · exact congrArg (fun t : Spin 2 => g j * t.val 1) (he j.val j.property)
      · exact congrArg (fun t : Spin 2 => a j.val * t.val 0) (he j.val j.property)
  have hs : (fun z : ↥Ω → Circle => XY.im (z i)) = sample Ω (observe (sine i.val)) :=
    funext fun z => (sample_sine i z).symm
  rw [Shell.weight,average_tilt (hw ▸ hf.continuous) (hw ▸ hf.pos),
    average_tilt (hw ▸ hf.continuous) (hw ▸ hf.pos),hs,
    hd _ ((wall_depends s i.val).mono (Finset.coe_subset.mpr hΩ)),
    hd _ (fun σ τ he => congrArg (fun t : Spin 2 => t.val 1) (he i.val i.property)),
    integral_resample_of_interior betaChi hΩ 0 (exterior 0) (observe (sine i.val) * outer a g)]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (ExternalField.resample_mul_exterior _ _ _ _ (outer_fill ha hg) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end

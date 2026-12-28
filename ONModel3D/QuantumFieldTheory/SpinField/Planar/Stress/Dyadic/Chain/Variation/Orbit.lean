module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Pose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Lift

/-!
# The exact orbit of a magnetic window

In the sensor units the global spatial variable is fixed. The inverse
action on that variable gives all three ordered velocity derivatives,
including their signs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Response.Root (dilate)
open scoped ContDiff

def orbit (W : Grid.Window) (k d : ℝ) (g : SpinGroup 3) (x : Point 2)
    (b : Label) (p : Domain) : ℝ :=
  W.value (orient g⁻¹ (pose (k*d) b (-p.1) p.2 - k • x))

def moving (W : Grid.Window) (k d : ℝ) (g : SpinGroup 3) (x : Point 2)
    (b : Label) (X : Motion) : Domain → ℝ :=
  space (speed k 0 X) (orbit W k d g x b)

variable (W : Grid.Window) (k d : ℝ) (g : SpinGroup 3) (x : Point 2)
    (b : Label) (X : Motion)

theorem smooth_orbit : ContDiff ℝ ∞ (orbit W k d g x b) := by
  have hj : ContDiff ℝ ∞ (fun p : Domain => (-p.1, p.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  have hp := (smooth_pose (k*d) b).comp hj
  have hv := hp.sub (contDiff_const (c := k • x))
  have hr := (orient g⁻¹).contDiff.comp hv
  exact W.smooth.comp hr

theorem smooth_moving : ContDiff ℝ ∞ (moving W k d g x b X) :=
  smooth_space (smooth_orbit W k d g x b) (smooth_speed k 0 X)

theorem orbit_value (t : ℝ) (q : Point 2) :
    orbit W k d g x b (t,q) =
      W.profile k none (spin b t * g) (q - k • pose d b t x) := by
  rw [Grid.Window.profile, pose_pull]
  rfl

theorem moving_value (t : ℝ) (q : Point 2) :
    moving W k d g x b X (t,q) =
      generator W k (spin b t * g) (pose d b t x) X (q - k • pose d b t x) :=
  space_profile (smooth_orbit W k d g x b) (orbit_value W k d g x b t) X q

theorem time_orbit :
    time (orbit W k d g x b) = moving W k d g x b (dilate d (probe b)) := by
  funext p
  obtain ⟨t,q⟩ := p
  have hs := smooth_orbit W k d g x b
  have ht := (has_time hs t q).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_add t) (add_zero t).symm
  have hv := (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const 0 t).prodMk (backward_derivative k d b q))

  have he : (fun r => orbit W k d g x b (t + r, q)) =
      fun r => orbit W k d g x b (t, pose (k * d) b (-r) q) := by
    funext r
    change W.value (orient _ (pose _ _ (-(t + r)) q - _)) =
      W.value (orient _ (pose _ _ (-t) (pose _ _ (-r) q) - _))
    rw [← pose_add, neg_add]
  rw [mul_one] at ht
  change HasDerivAt (fun r => orbit W k d g x b (t + r,q)) _ _ at ht
  rw [he] at ht
  simp only [neg_zero, pose_zero] at hv
  exact ht.unique hv

theorem time_moving :
    time (moving W k d g x b X) =
      space (speed k 0 X) (moving W k d g x b (dilate d (probe b))) := by
  rw [moving, time_space (smooth_orbit W k d g x b) (smooth_speed k 0 X),
    time_orbit]

theorem rate_moving (t : ℝ) (q : Point 2) :
    time (moving W k d g x b X) (t,q) =
      orderedProfile W k (spin b t * g) (pose d b t x) X (dilate d (probe b))
        (q - k • pose d b t x) := by
  rw [time_moving]
  exact space_generator (smooth_moving W k d g x b _)
    (moving_value W k d g x b _ t) X q

theorem acceleration_moving (t : ℝ) (q : Point 2) :
    time (time (moving W k d g x b X)) (t,q) =
      thirdProfile W k (spin b t * g) (pose d b t x) X (dilate d (probe b))
        (dilate d (probe b)) (q - k • pose d b t x) := by
  rw [time_moving, time_space (smooth_moving W k d g x b _) (smooth_speed k 0 X)]
  exact space_ordered (smooth_time (smooth_moving W k d g x b _))
    (rate_moving W k d g x b _ t) X q

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end

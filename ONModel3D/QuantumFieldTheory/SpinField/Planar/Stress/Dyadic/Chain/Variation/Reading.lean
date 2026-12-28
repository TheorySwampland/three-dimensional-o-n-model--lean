module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Modest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Sensor

/-!
# Actual moving sensors with a common origin and different mesh sizes

The position of a channel is in units of the plan spacing. Its moving
profile uses the ratio of the plan spacing to the individual length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open Critical NonGaussian StatisticalMechanics.PhaseDiagram
open Response.Root (dilate)

structure Plan where
  law : Grid.Law
  window : Grid.Window
  k : ℝ
  spacing : ℝ
  origin : Point 2
  cutoff : ℕ

structure Channel where
  length : ℝ
  frame : SpinGroup 3
  height : ℝ
  pos : Point 2
  color : Fin 2

namespace Channel

def shift (C : Channel) (a : Label) (t : ℝ) : Channel :=
  { C with frame := spin a t * C.frame, pos := pose 1 a t C.pos }

theorem shift_zero (C : Channel) (a : Label) : C.shift a 0 = C := by
  simp [shift, spin_zero, pose_zero]

end Channel

namespace Plan

variable (P : Plan) (C : Channel)

def center : Point 2 := P.origin + P.spacing • C.pos

def ratio : ℝ := P.spacing / C.length

def sensor : Rotation.Sensor :=
  ⟨C.length, C.frame, C.height, P.center C, C.color⟩

def shift (a : Label) (t : ℝ) : Point 2 :=
  P.origin - Grid.turn (spin a t) P.origin + (P.spacing * t) • (probe a).1

theorem sensor_shift (a : Label) (t : ℝ) :
    P.sensor (C.shift a t) = (P.sensor C).move (spin a t) (P.shift a t) := by
  have he : P.center (C.shift a t) = Grid.turn (spin a t) (P.center C) + P.shift a t := by
    simp only [center, Channel.shift, pose, shift, Grid.turn_add, Grid.turn_smul, smul_add,
      smul_smul, one_mul]
    abel
  simp only [sensor, Rotation.Sensor.move, he]
  rfl

def signal : Observable :=
  P.window.channel P.law P.cutoff P.k C.length C.frame C.height (P.center C) none C.color

def first (a : Label) : Observable :=
  sample P.law P.cutoff P.k C.length C.height (P.center C) C.color
    (firstFunction P.window P.k C.frame (P.ratio C • C.pos) (dilate (P.ratio C) (probe a)))

def second (a b : Label) : Observable :=
  sample P.law P.cutoff P.k C.length C.height (P.center C) C.color
    (scaledSecond P.window P.k C.frame C.pos (P.ratio C) a b)

def third (a b : Label) : Observable :=
  sample P.law P.cutoff P.k C.length C.height (P.center C) C.color
    (thirdFunction P.window P.k C.frame (P.ratio C • C.pos)
      (dilate (P.ratio C) (probe a)) (dilate (P.ratio C) (probe b))
      (dilate (P.ratio C) (probe b)))

def signalPath (b : Label) : Flow.Curve P.law :=
  integrated P.law P.cutoff P.k C.length C.height P.origin C.color
    (smooth_orbit P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b)

def firstPath (a b : Label) : Flow.Curve P.law :=
  integrated P.law P.cutoff P.k C.length C.height P.origin C.color
    (smooth_moving P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b
      (dilate (P.ratio C) (probe a)))

variable {P C}

private theorem sample_shift {F : Domain → ℝ} (hℓ : 0 < C.length)
    (b : Label) (t : ℝ) (f : C(Point 2, ℝ))
    (he : ∀ q, F (t,q) = f (q - P.k • (P.ratio C • (C.shift b t).pos))) :
    read P.law P.cutoff P.k C.length C.height P.origin C.color F t =
      ⇑(sample P.law P.cutoff P.k C.length C.height (P.center (C.shift b t)) C.color f) := by
  rw [read_eq P.law P.cutoff P.k C.length C.height P.origin C.color hℓ _ t f he,
    smul_smul, ratio, mul_div_cancel₀ _ hℓ.ne']
  rfl

theorem signalPath_val (P : Plan) (hℓ : 0 < C.length) (b : Label) (t : ℝ) :
    (P.signalPath C b).val t = P.signal (C.shift b t) := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (orbit P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b) t = _
  apply sample_shift (P := P) hℓ b t
    (sensorFunction P.window P.k (spin b t * C.frame) none)
  intro q
  rw [orbit_value, pose_scale]
  rfl

theorem signalPath_vel (P : Plan) (hℓ : 0 < C.length) (b : Label) (t : ℝ) :
    (P.signalPath C b).vel t = P.first (C.shift b t) b := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (time (orbit P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b)) t = _
  apply sample_shift (P := P) hℓ b t
    (firstFunction P.window P.k (spin b t * C.frame) (P.ratio C • (C.shift b t).pos)
      (dilate (P.ratio C) (probe b)))
  intro q
  rw [time_orbit, moving_value, pose_scale]
  rfl

theorem signalPath_acc (P : Plan) (hℓ : 0 < C.length) (b : Label) (t : ℝ) :
    (P.signalPath C b).acc t = P.second (C.shift b t) b b := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (time (time (orbit P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b))) t = _
  apply sample_shift (P := P) hℓ b t
    (scaledSecond P.window P.k (spin b t * C.frame) (C.shift b t).pos (P.ratio C) b b)
  intro q
  rw [time_orbit, rate_moving, pose_scale]
  rfl

theorem firstPath_val (P : Plan) (hℓ : 0 < C.length) (a b : Label) (t : ℝ) :
    (P.firstPath C a b).val t = P.first (C.shift b t) a := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (moving P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b
        (dilate (P.ratio C) (probe a))) t = _
  apply sample_shift (P := P) hℓ b t
    (firstFunction P.window P.k (spin b t * C.frame) (P.ratio C • (C.shift b t).pos)
      (dilate (P.ratio C) (probe a)))
  intro q
  rw [moving_value, pose_scale]
  rfl

theorem firstPath_vel (P : Plan) (hℓ : 0 < C.length) (a b : Label) (t : ℝ) :
    (P.firstPath C a b).vel t = P.second (C.shift b t) a b := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (time (moving P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b
        (dilate (P.ratio C) (probe a)))) t = _
  apply sample_shift (P := P) hℓ b t
    (scaledSecond P.window P.k (spin b t * C.frame) (C.shift b t).pos (P.ratio C) a b)
  intro q
  rw [rate_moving, pose_scale]
  rfl

theorem firstPath_acc (P : Plan) (hℓ : 0 < C.length) (a b : Label) (t : ℝ) :
    (P.firstPath C a b).acc t = P.third (C.shift b t) a b := by
  change read P.law P.cutoff P.k C.length C.height P.origin C.color
    (time (time (moving P.window P.k (P.ratio C) C.frame (P.ratio C • C.pos) b
        (dilate (P.ratio C) (probe a))))) t = _
  apply sample_shift (P := P) hℓ b t
    (thirdFunction P.window P.k (spin b t * C.frame) (P.ratio C • (C.shift b t).pos)
      (dilate (P.ratio C) (probe a)) (dilate (P.ratio C) (probe b))
      (dilate (P.ratio C) (probe b)))
  intro q
  rw [acceleration_moving, pose_scale]
  rfl

end Plan

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move the narrow observation window to time minus one, then
reflect its sites to positive time. The rounding errors vanish also
when the integration variables vary with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Stress.Multiple.Expansion.Window (Block)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror_reflect_apply)
open Plate.Lattice (position_reflect cell_limit reflect_involutive)

variable {n : ℕ} {x : Config 2 n}

def lens (a : Spacing) := zoomMesh (1/32) (by norm_num) a

def gain (u z : Spacing) : Spacing := ⟨u.val*z.val,mul_pos u.property z.property⟩

def origin (a : Spacing) := Collision.cell a (axisPoint (-1))

def front (a : Spacing) (x : Config 2 n) : Fin n → Site :=
  fun j => θ (origin a + Collision.cell (lens a) (x j))

def image (x : Config 2 n) : Config 2 n :=
  fun j => (coordinateFieldMirror 0).reflect (axisPoint (-1) + (1/32:ℝ) • x j)

theorem image_time (x : Config 2 n) (j : Fin n) :
    image x j 0 = 1 - x j 0 / 32 := by
  simp only [image,coordinateFieldMirror_reflect_apply,ite_true,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,axisPoint,Pi.single_eq_same]
  ring

theorem image_positive (h : ‖x‖ ≤ 17) (hi : Function.Injective (fun j => x j 0)) :
    Rotation.Positive 0 (image x) := by
  constructor
  · intro j
    have hu : |x j 0| ≤ 17 := ((norm_le_pi_norm (x j) 0).trans
      ((norm_le_pi_norm x j).trans h))
    rw [image_time]
    linarith only [(abs_le.mp hu).2]
  · intro j k he
    change image x j 0 = image x k 0 at he
    rw [image_time,image_time] at he
    apply hi
    change x j 0 = x k 0
    linarith only [he]

theorem lens_val (a : Spacing) : (lens a).val = 32 * a.val := by
  simp [lens,zoomMesh,Dilation.mesh]

theorem lens_vanishing (ha : Vanishing a) : Vanishing (lens ∘ a) :=
  zoomMesh_vanishing ha (by norm_num : (0:ℝ) < 1/32)

theorem site (a : Spacing) (w : Site) :
    position a (origin a + w) = position a (origin a) + (1/32:ℝ) • position (lens a) w := by
  funext i
  simp only [position,lens_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add]
  ring

theorem front_limit (ha : Vanishing a) {y : ℕ → Config 2 n}
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun k => position (a k) ∘ front (a k) (y k)) atTop (𝓝 (image x)) := by
  have hw := Equator.Magnetic.rounded_limit (lens_vanishing ha) hy
  have ho := cell_limit ha (axisPoint (-1))
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp only [Function.comp_apply,front,image,position_reflect,site]
  exact (coordinateFieldMirror 0).reflect.continuous.continuousAt.tendsto.comp
    (ho.add ((tendsto_pi_nhds.mp hw j).const_smul (1/32:ℝ)))

theorem front_correct (ha : Vanishing a) {y : ℕ → Config 2 n}
    (hy : Tendsto y atTop (𝓝 x)) (hp : Rotation.Positive 0 (image x)) :
    ∀ᶠ k in atTop, ∀ j, 0 < front (a k) (y k) j 0 := by
  have hv := front_limit ha hy
  refine eventually_all.mpr fun j => ?_
  have h₀ := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv j) 0).eventually_const_lt (hp.1 j)
  filter_upwards [h₀] with k hk
  change 0 < (a k).val * (front (a k) (y k) j 0 : ℝ) at hk
  exact Int.cast_pos.mp (pos_of_mul_pos_right hk (a k).property.le)

theorem draw_negative (z : Spacing) (l : Fin n → Fin 2) {w : Fin n → Site}
    (hw : ∀ j, 0 < w j 0) (c : ℝ) :
    negative (c • draw z l w) := by
  classical
  let T := Finset.univ.image (θ ∘ w)
  refine ⟨continuous_const.mul (continuous_draw _ _ _),T,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    simpa [axisReflection] using hw j
  intro σ τ he
  simp only [Pi.smul_apply,smul_eq_mul,draw]
  congr 2
  exact Finset.prod_congr rfl fun j hj => congrArg (fun s : Spin 2 => s.val (l j))
    (he _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end

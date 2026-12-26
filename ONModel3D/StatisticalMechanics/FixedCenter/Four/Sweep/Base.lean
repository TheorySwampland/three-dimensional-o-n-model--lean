module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Projection

/-! The lattice signal bound controls the zero-field responses of ordinary
coordinates and of the projected quadratic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Pressure (base)
open Compare (response leaf)

variable {N : ℕ+} {a b c : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  {hab : a ≠ b} {H : (Vertex T → Spin N) → ℝ} {P : Plan T R} {j : Fin R}
  {w F G : Table T R N}
variable {B : ℝ}

def coefficient (N : ℕ+) : ℝ := response N ^ 2 + (base N)⁻¹ ^ 2

theorem coefficient_nonneg (N : ℕ+) : 0 ≤ coefficient N :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Input.blend_le (hi : Input hab H P j B) (hH : Continuous H)
    (hP : P.Valid) (hw : Weight hab H P j w) (c : Fin N) :
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inl
      (blend hab c) i ω σ ^ 2) ≤ B * Real.sqrt (avg H P w) := by
  let f (d : Disc a b) (r : Spin N) :=
    radial a b c (joinSpin hab (d, 1)) * density hab d r
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_radial a b c).comp ((continuous_joinSpin hab).comp
      (continuous_fst.prodMk continuous_const))).mul (Record.continuous_joint_density hab)
  exact mixture_le hH hP hw (discLaw a b) hc fun d =>
    hi.scaled hH hP hw (Record.density_mem hab d) (abs_radial_le a b c _)

theorem scaled_deviation (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ)
    (P : Plan T R) (j : Fin R) (w : Table T R N) (g : Spin N → ℝ) (r : ℝ) :
    avg H P (fun i ω σ => w i ω σ *
      deviation hab H P j Sum.inl (fun y => r * g y) i ω σ ^ 2) =
    r ^ 2 * avg H P (fun i ω σ => w i ω σ *
      deviation hab H P j Sum.inl g i ω σ ^ 2) := by
  rw [← avg_const_mul]
  apply congrArg (avg H P)
  funext i ω σ
  simp only [deviation, prediction, Record.look_const_mul, LayerBridge.Capacity.mean_const_mul,
    ← mul_sub, mul_pow]
  ring

theorem Input.coordinate_le (hi : Input hab H P j B) (hB : 0 ≤ B)
    (hw : Weight hab H P j w) (d : Fin N) :
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inl
      (leaf a b 0 0 (fun y => y.val d)) i ω σ ^ 2) ≤
    coefficient N * B * Real.sqrt (avg H P w) := by
  have he : leaf a b 0 0 (fun y => y.val d) = fun y => response N * y.val d :=
    funext (Compare.leaf_zero a b d)
  rw [he, scaled_deviation hab H P j w (fun y => y.val d), mul_assoc (coefficient N)]
  exact (mul_le_mul_of_nonneg_left (hi w hw _ (Record.coordinate_mem hab d))
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))

theorem Input.radial_le (hi : Input hab H P j B) (hB : 0 ≤ B) (hH : Continuous H)
    (hP : P.Valid) (hw : Weight hab H P j w) (hca : c ≠ a) (hcb : c ≠ b) :
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inl
      (leaf a b 0 0 (radial a b c)) i ω σ ^ 2) ≤
    coefficient N * B * Real.sqrt (avg H P w) := by
  have he : leaf a b 0 0 (radial a b c) = fun y => (base N)⁻¹ * blend hab c y :=
    funext (leaf_radial hab hca hcb)
  rw [he, scaled_deviation, mul_assoc (coefficient N)]
  exact (mul_le_mul_of_nonneg_left (hi.blend_le hH hP hw c)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end

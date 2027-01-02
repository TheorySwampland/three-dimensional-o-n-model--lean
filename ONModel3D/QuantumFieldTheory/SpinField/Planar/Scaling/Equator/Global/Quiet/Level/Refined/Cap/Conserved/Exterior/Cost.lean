module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single integrable envelope controls the large-shell charge after multiplication by its radius, for both constant and rotational velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale reflected_scale reflected_word reflected_size)
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Visible.Spin (Family)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open Flux (formula Slice kernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d r t : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    (s : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary G₀ Δ d


variable {U : Point 2 → Point 2}
    {V : Family (Primary (magneticExtension (normalizedKernel Q)) Δ d)}

def Growth (U : Point 2 → Point 2) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ (u : Point 2) (b : Fin 3), |U (r • u) b| ≤ r * |U u b|

def cost (C : ℝ) (V : Family P₀) (U : Point 2 → Point 2) (u : Point 2) :=
  ∑ a, ∑ b, C * ‖(V a b).val‖ * |U u b| * |normal a u|

theorem integrable (C : ℝ) (V : Family P₀) (hu : Continuous U) :
    Integrable (cost C V U) := by
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  exact ((continuous_const.mul ((continuous_apply b).comp hu).abs).mul
    (normal_smooth a).continuous.abs).integrable_of_hasCompactSupport
    (normal_compact a).abs.mul_left

def density (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (y : Config 2 n)
    (U : Point 2 → Point 2) (r : ℝ) (u : Point 2) :=
  r^3 * ∑ a, current G l y U a (Flux.move r 0 u) * fderiv ℝ (cutoff r) (Flux.move r 0 u) (axis a)

theorem term {x y z a C : ℝ} (hr : 0 < r) (hx : r^4 * |x| ≤ C)
    (hy : |y| ≤ r * |a|) : r * |r^3 * (x * y * -(r⁻¹ * z))| ≤ C * |a| * |z| := by
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_mul,abs_of_pos (pow_pos hr _),
    abs_of_pos (inv_pos.mpr hr)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (by positivity)) (by positivity)) hr.le) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _))
  field_simp

theorem bound {C : ℝ} (l : Fin n → Fin 2) (hr : 1 ≤ r)
    (hv : ∀ u ∈ transition, ∀ v : P₀,
      r^4 * |Flux.read G₀ Δ d l (r • u) y v.val| ≤ C * ‖v.val‖)
    (hU : Growth U) (u : Point 2) :
    r * ‖density (kernel G₀ Δ d (fun a b => (V a b).val)) l y U r u‖ ≤ cost C V U u := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  simp only [density,current,gradient hr']
  simp only [Flux.kernel_entry,Flux.move,sub_zero,
    Finset.sum_mul,Finset.mul_sum,Real.norm_eq_abs,cost]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr'.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr'.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hu : u ∈ transition
  · exact term hr' (hv _ hu (V a b)) (hU r hr u b)
  have hn : normal a u = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hu (normal_support a h))
  simp only [hn,mul_zero,neg_zero,abs_zero,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end

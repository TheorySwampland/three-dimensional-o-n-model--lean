module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Dilation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Radial dilations of the actual charge vectors give eigenvectors of energy Δ+d−2 for translations and Δ+d−3 for rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Stress.WardFlux.Single
open Stress.Insertion.Radial.Mirror (killing_rigid)

variable {m : Fin 2} {U : Point 2 → Point 2} {q : ℝ} {u : Space G Δ}

include hc hb

theorem Acts.eigen (h : Slice G Δ d V) (hu : ContDiff ℝ ∞ U) (hk : Killing U)
    (hq : ∀ t : ℝ, 0 < t → ∀ x, U (t • x) = t^q • U x)
    (ha : Acts G Δ d V m U u) : Eigen G Δ (Δ+d-2-q) u := by
  intro t ht
  apply inner_vector_ext
  intro w
  have hy := w.good.shrink ht.1 ht.2
  have he := scale_charge hc hb h hu hk (hq t ht.1) w.good ht (Fin.cons m w.label)
  rw [vector_eq_state,flow_symm hc hb ht,flow_state hc hb ht w.label w.good,
    real_inner_smul_right,real_inner_smul_left,ha _ hy,ha _ w.good]
  unfold exterior at he
  rw [he]
  have hp : energy Δ w.length t * radialFactor Δ (t • w.point) =
      (energy Δ w.length t)⁻¹ * radialFactor Δ w.point := by
    change _ * (size Δ (t • w.point))⁻¹ = _ * (size Δ w.point)⁻¹
    rw [size_scale Δ ht.1]
    have hn := energy_pos Δ w.length ht.1
    have hs := size_pos Δ w.good
    field_simp
  rw [← mul_assoc,hp,energy_eq Δ w.length ht.1,← Real.rpow_neg ht.1.le]
  rw [mul_assoc,mul_left_comm (radialFactor _ _),← mul_assoc,← Real.rpow_add ht.1]
  congr 2
  push_cast
  ring

theorem Acts.force {v : Point 2} (h : Slice G Δ d V)
    (ha : Acts G Δ d V m (fun _ => v) u) : Eigen G Δ (Δ+d-2) u := by
  simpa only [sub_zero] using ha.eigen hc hb h contDiff_const (Killing.constant v)
    (q := 0) (fun t _ _ => by rw [Real.rpow_zero,one_smul])

theorem Acts.torque {R : Tensor} (hR : R.transpose = -R) (h : Slice G Δ d V)
    (ha : Acts G Δ d V m (velocity R 0) u) : Eigen G Δ (Δ+d-3) u := by
  have hv : ContDiff ℝ ∞ (velocity R 0) := by
    refine contDiff_pi.mpr fun i => ?_
    simp only [velocity,Pi.add_apply,Matrix.mulVec,dotProduct]
    fun_prop
  rw [show Δ+d-3 = Δ+d-2-1 by ring]
  exact ha.eigen hc hb h hv (killing_rigid hR 0)
    (fun t _ x => by simp [velocity,Matrix.mulVec_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end

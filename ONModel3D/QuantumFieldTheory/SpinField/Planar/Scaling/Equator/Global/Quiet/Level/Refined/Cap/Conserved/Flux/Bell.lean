module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
import Mathlib.Tactic.Ring

/-! The gradient of a pulled-back cutoff and the shell volume have reciprocal scale factors. The same cutoff isolates each chosen slot. -/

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

theorem move_integral (F : Point 2 → ℝ) (p : Point 2) (ht : 0 < t) :
    (∫ x, F x) = ∫ u, t^3 * F (move t p u) := by
  rw [integral_scale_shift F 0 ht]
  simpa only [move,zero_add] using
    (integral_sub_right_eq_self (μ := volume) (fun u => t^3 * F (t • u)) p).symm

theorem move_smooth (t : ℝ) (p : Point 2) : ContDiff ℝ ∞ (move t p) :=
  (contDiff_id.sub contDiff_const).const_smul t

theorem move_deriv {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x p : Point 2) (t : ℝ)
    (a : Fin 3) :
    fderiv ℝ (g ∘ move t p) x (axis a) =
      t * fderiv ℝ g (move t p x) (axis a) := by
  have hm : HasFDerivAt (move t p) (t • ContinuousLinearMap.id ℝ (Point 2)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).const_smul t
  have hf := ((hg.differentiable (by simp) (move t p x)).hasFDerivAt.comp x hm)
  rw [hf.fderiv,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_eq_mul]

theorem pull {g : Point 2 → ℝ} (ht : 0 < t) (p : Point 2) (e : Equiv.Perm (Fin n))
    (k : Fin n) (hg : Captures g (move t p ∘ y ∘ e) k) :
    Captures (g ∘ move t p) y (e k) := by
  refine ⟨hg.smooth.comp (move_smooth t p),?_,?_⟩
  · exact (hg.compact.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')).comp_homeomorph
      (Homeomorph.subRight p)
  intro b
  have he := hg.local_eq (e.symm b)
  simp only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.symm_apply_eq] at he
  exact he.comp_tendsto (move_smooth t p).continuous.continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end

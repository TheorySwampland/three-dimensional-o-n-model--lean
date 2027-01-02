module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Linear
import Mathlib.Tactic.Ring

/-! Real Hilbert representatives of both components of an iterated complex directional derivative, valid at any smooth point of a magnetic state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : E → H} {r s w : H}

def read (r s w : H) := (⟪r,w⟫:ℂ) + I * ⟪s,w⟫

theorem read_re (r s w : H) : (read r s w).re = ⟪r,w⟫ := by simp [read]

theorem read_im (r s w : H) : (read r s w).im = ⟪s,w⟫ := by simp [read]

theorem smooth_inner (hu : ContDiffAt ℝ ∞ u x) (w : H) :
    ContDiffAt ℝ ∞ (fun z => (⟪u z,w⟫:ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x (hu.inner ℝ contDiffAt_const)

theorem smooth_read (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (w : H) :
    ContDiffAt ℝ ∞ (fun z => read (u z) (v z) w) x :=
  (smooth_inner hu w).add (contDiffAt_const.mul (smooth_inner hv w))

theorem inner_deriv (hu : DifferentiableAt ℝ u x) (w : H) (a : E) :
    fderiv ℝ (fun z => (⟪u z,w⟫:ℂ)) x a = (⟪fderiv ℝ u x a,w⟫:ℂ) := by
  have hd := (through hu a).inner ℝ (hasDerivAt_const (0:ℝ) w)
  rw [inner_zero_right,zero_add] at hd
  exact (through (Complex.ofRealCLM.differentiableAt.comp x
    (hu.inner ℝ (differentiableAt_const w))) a).unique hd.ofReal_comp

theorem represent (a b : E) (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) :
    ∃ r s : H, ∀ w : H, read r s w = jet a b k (fun z => (⟪u z,w⟫:ℂ)) x := by
  induction k generalizing u with
  | zero => exact ⟨u x,0,fun w => by simp [read,jet_zero]⟩
  | succ k ih =>
    let A (d : E) (y : E) := fderiv ℝ u y d
    have hs (d : E) : ContDiffAt ℝ ∞ (A d) x :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    obtain ⟨p,q,hp⟩ := ih (hs a)
    obtain ⟨r,s,hr⟩ := ih (hs b)
    refine ⟨p-s,q+r,fun w => ?_⟩
    have he : step a b (fun z => (⟪u z,w⟫:ℂ)) =ᶠ[𝓝 x]
        fun z => (⟪A a z,w⟫:ℂ) + I * ⟪A b z,w⟫ := by
      filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      rw [step,inner_deriv (hz.differentiableAt one_ne_zero),
        inner_deriv (hz.differentiableAt one_ne_zero)]
    rw [jet_last,(congr_jet a b k he).eq_of_nhds,
      jet_add a b k (smooth_inner (hs a) w) (contDiffAt_const.mul (smooth_inner (hs b) w)),
      constant_mul _ _ _ _ (smooth_inner (hs b) w),← hp,← hr]
    apply Complex.ext <;> simp [read,inner_add_left,sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end

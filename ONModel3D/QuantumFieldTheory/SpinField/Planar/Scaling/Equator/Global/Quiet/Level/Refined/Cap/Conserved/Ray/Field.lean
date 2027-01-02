module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Vector
import Mathlib.Tactic.Ring

/-! Choose representatives coherently at all points by differentiating the state-valued function. Repeated complex derivatives keep both real components smooth. -/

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

def part (u : E → H) (a : E) (x : E) := fderiv ℝ u x a

def field (a b : E) : ℕ → (E → H) → E → H × H
  | 0, u, x => (u x,0)
  | k+1,u,x =>
    let r := field a b k (part u a) x
    let s := field a b k (part u b) x
    (r.1-s.2,r.2+s.1)

theorem smooth_part (a : E) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (part u a) x :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smooth_field (a b : E) (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (field a b k u) x := by
  induction k generalizing u with
  | zero => exact hu.prodMk contDiffAt_const
  | succ k ih =>
    have hr := ih (smooth_part a hu)
    have hs := ih (smooth_part b hu)
    exact (hr.fst.sub hs.snd).prodMk (hr.snd.add hs.fst)

theorem field_read (a b : E) (k : ℕ) (hu : ContDiffAt ℝ ∞ u x) (w : H) :
    read (field a b k u x).1 (field a b k u x).2 w =
      jet a b k (fun z => (⟪u z,w⟫:ℂ)) x := by
  induction k generalizing u with
  | zero => simp [field,read,jet_zero]
  | succ k ih =>
    have hs := smooth_inner (smooth_part a hu) w
    have ht := smooth_inner (smooth_part b hu) w
    have he : step a b (fun z => (⟪u z,w⟫:ℂ)) =ᶠ[𝓝 x]
        fun z => (⟪part u a z,w⟫:ℂ) + I * ⟪part u b z,w⟫ := by
      filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      rw [step,inner_deriv (hz.differentiableAt one_ne_zero),
        inner_deriv (hz.differentiableAt one_ne_zero)]
      rfl
    rw [jet_last,(congr_jet a b k he).eq_of_nhds,
      jet_add a b k hs (contDiffAt_const.mul ht),constant_mul _ _ _ _ ht,
      ← ih (smooth_part a hu),← ih (smooth_part b hu),field]
    apply Complex.ext <;> simp [read,inner_add_left,sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end

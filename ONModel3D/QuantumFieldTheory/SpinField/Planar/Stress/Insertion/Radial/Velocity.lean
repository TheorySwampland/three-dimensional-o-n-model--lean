module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Difference
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


namespace Gram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : E → H} {s : Set E} {x y : E}

/-- Smooth scalar products on the given open domain. -/
def Smooth (f : E → H) (s : Set E) : Prop :=
  IsOpen s ∧ ∀ x ∈ s, ∀ y ∈ s,
    ContDiffAt ℝ ∞ (fun z : E × E => ⟪f z.1, f z.2⟫_ℝ) (x,y)

def vel (f : E → H) (v x : E) : H := deriv (fun t : ℝ => f (x + t • v)) 0

theorem Smooth.line (h : Smooth f s) (hx : x ∈ s) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (vel f v x) 0 := by
  apply DifferentiableAt.hasDerivAt
  apply differentiable_curve
  let a := fun z : ℝ × ℝ => (x + z.1 • v, x + z.2 • v)
  have ha : ContDiffAt ℝ ∞ a (0,0) := by unfold a; fun_prop
  have he : a (0,0) = (x,x) := by simp [a]
  exact ContDiffAt.comp (0,0) (f := a)
    (g := fun z => ⟪f z.1, f z.2⟫_ℝ) (by rw [he]; exact h.2 x hx x hx) ha

private theorem along {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : A → ℝ} {a : A} (h : DifferentiableAt ℝ g a) (v : A) :
    HasDerivAt (fun t : ℝ => g (a + t • v)) (fderiv ℝ g a v) 0 := by
  have hu : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a)
  have hg : HasFDerivAt g (fderiv ℝ g a) (a + (0:ℝ) • v) := by
    simpa using h.hasFDerivAt
  exact hg.comp_hasDerivAt 0 hu

theorem Smooth.inner_vel (h : Smooth f s) (hx : x ∈ s) (hy : y ∈ s) (v : E) :
    ⟪vel f v x, f y⟫_ℝ =
      fderiv ℝ (fun z : E × E => ⟪f z.1, f z.2⟫_ℝ) (x,y) (v,0) := by
  have hl := (h.line hx v).inner ℝ (hasDerivAt_const (0:ℝ) (f y))
  have hr := along ((h.2 x hx y hy).differentiableAt (by simp)) (v,0)
  simp only [inner_zero_right, zero_add] at hl
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero] at hr
  exact hl.unique hr

theorem Smooth.left (h : Smooth f s) (hx : x ∈ s) (hy : y ∈ s) (v : E) :
    ContDiffAt ℝ ∞ (fun z : E × E => ⟪vel f v z.1, f z.2⟫_ℝ) (x,y) := by
  have hs := (h.2 x hx y hy).fderiv_right (m := ∞) (by simp)
  refine (hs.clm_apply (contDiffAt_const (c := (v,0)))).congr_of_eventuallyEq ?_
  filter_upwards [(h.1.prod h.1).mem_nhds (x := (x,y)) ⟨hx,hy⟩] with z hz
  exact h.inner_vel hz.1 hz.2 v

theorem Smooth.inner_vel_vel (h : Smooth f s) (hx : x ∈ s) (hy : y ∈ s) (v w : E) :
    ⟪vel f v x, vel f w y⟫_ℝ =
      fderiv ℝ (fun z : E × E => ⟪vel f v z.1, f z.2⟫_ℝ) (x,y) (0,w) := by
  have hl := (hasDerivAt_const (0:ℝ) (vel f v x)).inner ℝ (h.line hy w)
  have hr := along ((h.left hx hy v).differentiableAt (by simp)) (0,w)
  simp only [inner_zero_left, add_zero] at hl
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero] at hr
  exact hl.unique hr

theorem Smooth.velocity (h : Smooth f s) (v : E) : Smooth (vel f v) s := by
  refine ⟨h.1, fun x hx y hy => ?_⟩
  have hs := (h.left hx hy v).fderiv_right (m := ∞) (by simp)

  refine (hs.clm_apply (contDiffAt_const (c := (0,v)))).congr_of_eventuallyEq ?_
  filter_upwards [(h.1.prod h.1).mem_nhds (x := (x,y)) ⟨hx,hy⟩] with z hz
  exact h.inner_vel_vel hz.1 hz.2 v v

theorem Smooth.zero (h : Smooth f s) (hx : x ∈ s) (v : E) {z : H}
    (hz : ∀ y ∈ s, ⟪z, f y⟫_ℝ = 0) : ⟪z, vel f v x⟫_ℝ = 0 := by
  have hd := (hasDerivAt_const (0:ℝ) z).inner ℝ (h.line hx v)
  simp only [inner_zero_left, add_zero] at hd
  refine hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
  have he : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  filter_upwards [he (h.1.mem_nhds hx)] with t ht
  exact hz _ ht

end Gram

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

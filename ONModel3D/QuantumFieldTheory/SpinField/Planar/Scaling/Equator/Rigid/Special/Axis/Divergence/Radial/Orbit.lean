module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Heat
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Vector functions on the Euclidean half-space that are orbits of heat
and of the plane translations. They are smooth, and their derivatives
are orbits again. Their inner products depend on the difference of the
positions, with reflected time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter
open Probe (Clock)
open Local (cool cool_add cool_bound)
open scoped ContDiff InnerProductSpace Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E}

/-- Unitary plane translations commuting with the clock, smooth after heat. -/
structure Shifts (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) : Prop where
  zero : V 0 = 1
  add : ∀ y z, V (y+z) = V y * V z
  adjoint : ∀ y, star (V y) = V (-y)
  clock : ∀ y {z : ℂ}, 0 ≤ z.im → Commute (V y) (C z)
  smooth : ∀ i, ∀ d > (0:ℝ), ContDiff ℝ ∞ fun h : ℝ => V (EuclideanSpace.single i h) * cool C d

def upper : Set (ℝ × Plane) := {q | 0 < q.1}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const continuous_fst

/-- An orbit of the heat semigroup and the plane translations. -/
structure Orbit (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (f : ℝ × Plane → E) : Prop where
  moves : ∀ q ∈ upper, ∀ r : ℝ, 0 ≤ r → ∀ y : Plane, f (q.1+r,q.2+y) = V y (cool C r (f q))

theorem cool_smooth (h : Clock C Ω) : ContDiffOn ℝ ∞ (fun r : ℝ => cool C r) (Ioi 0) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hc : ContDiffOn ℂ ∞ C {z : ℂ | 0 < z.im} := h.differentiable.contDiffOn ho
  have hr : ContDiff ℝ ∞ fun r : ℝ => (r:ℂ) * Complex.I :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (hc.restrict_scalars ℝ).comp hr.contDiffOn fun r hr' => by simpa using hr'

private theorem split (y : Plane) :
    y = EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1) := by
  ext i
  fin_cases i <;> simp

namespace Orbit

variable {f g : ℝ × Plane → E}

private theorem apply_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → E →L[ℂ] E}
    {u : X → E} {q : X} (hA : ContDiffAt ℝ ∞ A q) (hu : ContDiffAt ℝ ∞ u q) :
    ContDiffAt ℝ ∞ (fun p => A p (u p)) q :=
  (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).contDiff.restrict_scalars ℝ).contDiffAt).comp q
    (hA.prodMk hu)

/-- Around each point the orbit is a product of smooth operator functions. -/
theorem smooth (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) : ContDiffOn ℝ ∞ f upper := by
  intro q hq
  have hq' : 0 < q.1 := hq
  let d := q.1/4
  have hd : 0 < d := by unfold d; positivity
  let x := f (d,0)
  let G (p : ℝ × Plane) := (V (EuclideanSpace.single 0 (p.2 0)) * cool C d)
    ((V (EuclideanSpace.single 1 (p.2 1)) * cool C d) (cool C (p.1-3*d) x))
  have hc (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × Plane => p.2 i :=
    ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff).comp contDiff_snd
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × Plane => cool C (p.1-3*d)) q := by
    have hs := (cool_smooth h).contDiffAt (x := q.1-3*d) (Ioi_mem_nhds (by unfold d; linarith only [hq']))
    exact ContDiffAt.comp (g := fun r : ℝ => cool C r) (f := fun p : ℝ × Plane => p.1-3*d) q hs
      (contDiffAt_fst.sub contDiffAt_const)
  have hG : ContDiffAt ℝ ∞ G q :=
    apply_smooth (((hV.smooth 0 d hd).comp (hc 0)).contDiffAt)
      (apply_smooth (((hV.smooth 1 d hd).comp (hc 1)).contDiffAt) (apply_smooth ht contDiffAt_const))
  refine (hG.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hn : {p : ℝ × Plane | 3*d < p.1} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (by change 3*d < q.1; unfold d; linarith only [hq'])
  filter_upwards [hn] with p hp
  have hp' : 3*d < p.1 := hp
  have h₁ : p = (d+(p.1-d),(0:Plane)+p.2) := by ext1 <;> simp
  have h₂ : cool C (p.1-d) = cool C d * (cool C d * cool C (p.1-3*d)) := by
    rw [← cool_add h hd.le (by linarith only [hp']),← cool_add h hd.le (by linarith only [hp',hd])]
    congr 1
    ring
  have h₃ : Commute (V (EuclideanSpace.single 1 (p.2 1))) (cool C d) :=
    hV.clock _ (z := (d:ℂ)*Complex.I) (by simpa using hd.le)
  calc
    f p = V p.2 (cool C (p.1-d) x) := by
      conv_lhs => rw [h₁]
      exact hf.moves (d,0) hd (p.1-d) (by linarith only [hp',hd]) p.2
    _ = (V (EuclideanSpace.single 0 (p.2 0)) * V (EuclideanSpace.single 1 (p.2 1)) *
        (cool C d * (cool C d * cool C (p.1-3*d)))) x := by
      rw [← hV.add,← split,← h₂]
      rfl
    _ = G p := by
      change _ = (V _ * cool C d * (V _ * cool C d * cool C (p.1-3*d))) x
      congr 1
      simp only [mul_assoc]
      congr 1
      exact h₃.left_comm _

end Orbit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end

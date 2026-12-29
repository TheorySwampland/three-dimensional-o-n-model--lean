module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cross
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Inner products of two orbits depend only on the total time and on the
difference of the plane positions. On the time axis they continue to a
bounded holomorphic profile on the right half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter
open Probe (Clock)
open Critical.Rotation (rightPlane)
open Local (cool cool_add cool_bound)
open scoped InnerProductSpace Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {f g : ℝ × Plane → E}

theorem cool_star (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) : star (cool C r) = cool C r := by
  rw [cool,← h.adjoint (by simpa using hr)]
  simp

theorem cool_inner (h : Clock C Ω) {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    ⟪cool C r x,y⟫_ℂ = ⟪x,cool C r y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,cool_star h hr]

theorem Shifts.inner (hV : Shifts C V) (y : Plane) (u v : E) : ⟪V y u,v⟫_ℂ = ⟪u,V (-y) v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,hV.adjoint]

namespace Orbit

omit [CompleteSpace E] in
theorem base (hf : Orbit C V f) {d : ℝ} (hd : 0 < d) {p : ℝ × Plane} (hp : d ≤ p.1) :
    f p = V p.2 (cool C (p.1-d) (f (d,0))) := by
  have h := hf.moves (d,0) hd (p.1-d) (sub_nonneg.mpr hp) p.2
  rwa [add_sub_cancel,zero_add] at h

/-- Both orbits are moved back to a common small time. -/
theorem read (hf : Orbit C V f) (hg : Orbit C V g) (h : Clock C Ω) (hV : Shifts C V) {d : ℝ}
    (hd : 0 < d) {p q : ℝ × Plane} (hp : d ≤ p.1) (hq : d ≤ q.1) :
    ⟪f p,g q⟫_ℂ = ⟪f (d,0),V (q.2-p.2) (cool C (p.1+q.1-2*d) (g (d,0)))⟫_ℂ := by
  have hp' := sub_nonneg.mpr hp
  have hq' := sub_nonneg.mpr hq
  have hc (y : Plane) (x : E) : cool C (p.1-d) (V y x) = V y (cool C (p.1-d) x) :=
    DFunLike.congr_fun (hV.clock y (by simpa using hp')).eq.symm x
  have ha : V (-p.2) (V q.2 (cool C (q.1-d) (g (d,0)))) =
      V (q.2-p.2) (cool C (q.1-d) (g (d,0))) := by
    rw [show q.2-p.2 = -p.2+q.2 from sub_eq_neg_add _ _,hV.add]
    rfl
  have hb : cool C (p.1+q.1-2*d) = cool C (p.1-d) * cool C (q.1-d) := by
    rw [← cool_add h hp' hq']
    congr 1
    ring
  rw [hf.base hd hp,hg.base hd hq,hV.inner,ha,cool_inner h hp',hc,hb]
  rfl

theorem pair (hf : Orbit C V f) (hg : Orbit C V g) (h : Clock C Ω) (hV : Shifts C V)
    {p q p' q' : ℝ × Plane} (hp : p ∈ upper) (hq : q ∈ upper) (hp' : p' ∈ upper) (hq' : q' ∈ upper)
    (ht : p.1+q.1 = p'.1+q'.1) (hy : q.2-p.2 = q'.2-p'.2) : ⟪f p,g q⟫_ℂ = ⟪f p',g q'⟫_ℂ := by
  let d := min (min p.1 q.1) (min p'.1 q'.1)
  have hd : 0 < d := lt_min (lt_min hp hq) (lt_min hp' hq')
  rw [hf.read hg h hV hd ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)),
    hf.read hg h hV hd ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)),ht,hy]

theorem norm_anti (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {s t : ℝ} (hs : 0 < s)
    (ht : s ≤ t) : ‖f (t,0)‖ ≤ ‖f (s,0)‖ := by
  rw [hf.base hs (p := (t,0)) ht,hV.zero]
  exact cool_bound h (sub_nonneg.mpr ht) _

end Orbit

/-- The continuation of the axis values. The base point moves with the
real part, so one formula serves the whole half-plane. -/
def profile (C : ℂ → E →L[ℂ] E) (f : ℝ × Plane → E) (z : ℂ) : ℂ :=
  ⟪f (z.re/4,0),C ((z-(z.re/2:ℝ))*Complex.I) (f (z.re/4,0))⟫_ℂ

private theorem profile_base (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {d : ℝ}
    (hd : 0 < d) {z : ℂ} (hz : 4*d ≤ z.re) :
    profile C f z = ⟪f (d,0),C ((z-(2*d:ℝ))*Complex.I) (f (d,0))⟫_ℂ := by
  have ha : 0 ≤ z.re/4-d := by linarith only [hz]
  have h₁ : 0 ≤ (((z.re/4-d:ℝ):ℂ)*Complex.I).im := by simpa using ha
  have h₂ : 0 ≤ ((z-(z.re/2:ℝ))*Complex.I).im := by
    simp
    linarith only [hz,hd]
  rw [profile,hf.base hd (p := (z.re/4,0)) (by linarith only [hz]),hV.zero]
  change ⟪cool C _ _,C _ (C _ _)⟫_ℂ = _
  rw [cool_inner h ha]
  change ⟪_,(C _ * (C _ * C _)) _⟫_ℂ = _
  rw [← h.add h₂ h₁,← h.add h₁ (by rw [Complex.add_im]; exact add_nonneg h₂ h₁)]
  congr 3
  push_cast
  ring

theorem profile_diff (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) :
    DifferentiableOn ℂ (profile C f) rightPlane := by
  intro z hz
  have hz' : 0 < z.re := hz
  let d := z.re/8
  have hd : 0 < d := by unfold d; positivity
  have ho : {w : ℂ | 4*d < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change 4*d < z.re; unfold d; linarith only [hz'])
  have hi : 0 < ((z-(2*d:ℝ))*Complex.I).im := by
    simp
    unfold d
    linarith only [hz']
  have hc : DifferentiableAt ℂ (fun w => C w (f (d,0))) ((z-(2*d:ℝ))*Complex.I) :=
    (h.orbit _).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi)
  have hs : DifferentiableAt ℂ (fun w : ℂ => ⟪f (d,0),C ((w-(2*d:ℝ))*Complex.I) (f (d,0))⟫_ℂ) z :=
    (innerSL ℂ (f (d,0))).differentiableAt.comp z
      (DifferentiableAt.comp (g := fun w => C w (f (d,0))) (f := fun w : ℂ => (w-(2*d:ℝ))*Complex.I) z
        hc (by fun_prop))
  refine (hs.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ho] with w hw
  exact profile_base hf h hV hd (le_of_lt hw)

theorem profile_bound (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ z : ℂ, δ ≤ z.re → ‖profile C f z‖ ≤ B := by
  refine ⟨‖f (δ/4,0)‖*‖f (δ/4,0)‖,fun z hz => (norm_inner_le_norm _ _).trans ?_⟩
  have hn := hf.norm_anti h hV (s := δ/4) (t := z.re/4) (by positivity) (by linarith only [hz])
  have hi : 0 ≤ ((z-(z.re/2:ℝ))*Complex.I).im := by
    simp
    linarith only [hz,hδ]
  exact mul_le_mul hn ((((C _).le_of_opNorm_le (h.bound hi) _).trans_eq (one_mul _)).trans hn)
    (norm_nonneg _) (norm_nonneg _)

theorem profile_real (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {r : ℝ} (hr : 0 < r) :
    profile C f r = ⟪f (r/2,0),f (r/2,0)⟫_ℂ := by
  have hd : 0 < r/4 := by positivity
  rw [hf.read hf h hV hd (p := (r/2,0)) (q := (r/2,0)) (by change r/4 ≤ r/2; linarith only [hr])
    (by change r/4 ≤ r/2; linarith only [hr]),sub_zero,hV.zero,profile,Complex.ofReal_re]
  change ⟪_,C _ _⟫_ℂ = ⟪_,C _ _⟫_ℂ
  congr 3
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end

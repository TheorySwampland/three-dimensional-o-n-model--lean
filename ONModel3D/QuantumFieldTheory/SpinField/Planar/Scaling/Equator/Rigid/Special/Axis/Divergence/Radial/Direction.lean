module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Primitive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The primitive has the expected derivative in every direction. On a ray
its pairing has a second derivative equal to the contracted two-point
tensor of the one-form. A spherical contraction gives a spherical pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter
open Probe (Clock)
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E}

/-- The contraction of the one-form with a direction. -/
def along (w : Fin 3 → ℝ × Plane → E) (a : ℝ) (y : Plane) (q : ℝ × Plane) : E :=
  a • w 0 q + ∑ i : Fin 2, y i • w i.succ q

theorem along_smul (r a : ℝ) (y : Plane) (q : ℝ × Plane) :
    along w (r*a) (r • y) q = r • along w a y q := by
  simp only [along,smul_add,Finset.smul_sum,mul_smul,PiLp.smul_apply,smul_eq_mul]

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem Form.along_orbit (hw : Form C V w) (a : ℝ) (y : Plane) : Orbit C V (along w a y) := by
  constructor
  intro q hq r hr z
  simp only [along,(hw.orbit _).moves q hq r hr z,map_add,map_sum,
    ContinuousLinearMap.map_smul_of_tower]

theorem Form.direction (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (a : ℝ) (y : Plane)
    {q : ℝ × Plane} (hq : q ∈ upper) :
    HasDerivAt (fun r : ℝ => primitive w (q.1+r*a,q.2+r • y)) (along w a y q) 0 := by
  have hd : HasFDerivAt (primitive w) (fderiv ℝ (primitive w) q) q :=
    ((((hw.primitive_orbit h hV).smooth h hV).contDiffAt (upper_open.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  let L := fderiv ℝ (primitive w) q
  have hc (a : ℝ) (y : Plane) :
      HasDerivAt (fun r : ℝ => primitive w (q.1+r*a,q.2+r • y)) (L (a,y)) 0 := by
    have hl : HasDerivAt (fun r : ℝ => (q.1+r*a,q.2+r • y)) (a,y) 0 := by
      have h₁ : HasDerivAt (fun r : ℝ => q.1+r*a) a 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add q.1
      have h₂ : HasDerivAt (fun r : ℝ => q.2+r • y) y 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add q.2
      exact h₁.prodMk h₂
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hd hl (by simp)
  have h₀ : L (1,0) = w 0 q := by
    refine (hc 1 0).unique ((hw.primitive_time h hV hq).congr_of_eventuallyEq (.of_forall fun r => ?_))
    simp
  have hi (i : Fin 2) : L (0,EuclideanSpace.single i 1) = w i.succ q := by
    refine (hc 0 _).unique ((hw.primitive_side h hV i hq).congr_of_eventuallyEq (.of_forall fun r => ?_))
    dsimp only
    rw [mul_zero,add_zero,show r • EuclideanSpace.single i (1:ℝ) = EuclideanSpace.single i r by
      ext j; by_cases hj : j = i <;> simp [hj]]
  have he : ((a,y) : ℝ × Plane) = a • ((1,0) : ℝ × Plane) +
      ∑ i : Fin 2, y i • ((0,EuclideanSpace.single i 1) : ℝ × Plane) := by
    ext i
    · simp
    · fin_cases i <;> simp
  have hh := hc a y
  rw [he,map_add,map_sum,map_smul,h₀] at hh
  simpa only [map_smul,hi,← he] using! hh

/-- The two-point tensor contracted with the separation on both sides. -/
def contraction (w : Fin 3 → ℝ × Plane → E) (a : ℝ) (y : Plane) : ℂ :=
  ⟪along w a (-y) (a/2,0),along w a y (a/2,y)⟫_ℂ

/-- The contracted tensor depends only on the length of the separation. -/
def Spherical (w : Fin 3 → ℝ × Plane → E) : Prop :=
  ∀ a b : ℝ, ∀ y z : Plane, 0 < a → 0 < b → a^2+‖y‖^2 = b^2+‖z‖^2 → contraction w a y = contraction w b z

private theorem affine {f g : ℝ → ℂ} (hf : ∀ r : ℝ, 0 ≤ r → HasDerivAt f (g r) r)
    (hg : ∀ r : ℝ, 0 ≤ r → HasDerivAt g 0 r) (ht : Tendsto f atTop (𝓝 0)) : f 0 = 0 := by
  have hc (r : ℝ) (hr : 0 ≤ r) : g r = g 0 :=
    constant_of_has_deriv_right_zero (fun s hs => (hg s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hg s hs.1).hasDerivWithinAt) r ⟨hr,le_rfl⟩
  have hl (r : ℝ) (hr : 0 ≤ r) : f r - (r:ℂ)*g 0 = f 0 := by
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun s : ℝ => f s - (s:ℂ)*g 0) 0 s := by
      have := (hf s hs).sub ((hasDerivAt_id s).ofReal_comp.mul_const (g 0))
      simpa [hc s hs] using! this
    have := constant_of_has_deriv_right_zero (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s hs.1).hasDerivWithinAt) r ⟨hr,le_rfl⟩
    simpa using this
  have hi : Tendsto (fun r : ℝ => (r:ℂ)⁻¹) atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at hh
    exact hh.congr fun r => Complex.ofReal_inv r
  have hz : g 0 = 0 := by
    have h₁ : Tendsto (fun r : ℝ => (r:ℂ)⁻¹*(f r - f 0)) atTop (𝓝 0) := by
      simpa using hi.mul (ht.sub_const (f 0))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h₁
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← hl r hr.le,sub_sub_cancel,inv_mul_cancel_left₀ hr']
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [← hl r hr,hz,mul_zero,sub_zero]

private theorem ray_scale (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) {a : ℝ} (ha : 0 < a)
    (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    ⟪along w a (-y) (a/2+r*a,-(r • y)),along w a y (a/2,y)⟫_ℂ =
      (((1+r)^2)⁻¹ : ℝ) * contraction w ((1+r)*a) ((1+r) • y) := by
  have h₁ : 0 < 1+r := by positivity
  have hp := (hw.along_orbit a (-y)).pair (hw.along_orbit a y) h hV (p := (a/2+r*a,-(r • y))) (q := (a/2,y))
    (p' := ((1+r)*a/2,0)) (q' := ((1+r)*a/2,(1+r) • y))
    (by change 0 < a/2+r*a; positivity) (by change 0 < a/2; positivity)
    (by change 0 < (1+r)*a/2; positivity) (by change 0 < (1+r)*a/2; positivity) (by dsimp only; ring)
    (by dsimp only; module)
  rw [hp,contraction,← smul_neg,along_smul,along_smul,← Complex.coe_smul (1+r),
    ← Complex.coe_smul (1+r),inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have h₂ : ((1+r:ℝ):ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  rw [Complex.ofReal_inv,Complex.ofReal_pow]
  field_simp

/-- A closed one-form with spherical contraction has a spherical pairing. -/
theorem Form.spherical (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (hs : Spherical w)
    {a b : ℝ} {y z : Plane} (ha : 0 < a) (hb : 0 < b) (he : a^2+‖y‖^2 = b^2+‖z‖^2) :
    ⟪primitive w (a/2,0),primitive w (a/2,y)⟫_ℂ = ⟪primitive w (b/2,0),primitive w (b/2,z)⟫_ℂ := by
  let f (a : ℝ) (y : Plane) (r : ℝ) := ⟪primitive w (a/2,0),primitive w (a/2+r*a,y+r • y)⟫_ℂ
  let g (a : ℝ) (y : Plane) (r : ℝ) := ⟪primitive w (a/2+r*a,-(r • y)),along w a y (a/2,y)⟫_ℂ
  let k (a : ℝ) (y : Plane) (r : ℝ) :=
    ⟪along w a (-y) (a/2+r*a,-(r • y)),along w a y (a/2,y)⟫_ℂ
  have hup {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (y : Plane) : (a/2+r*a,y) ∈ upper := by
    change 0 < a/2+r*a
    positivity
  have hO := hw.primitive_orbit h hV
  have hf {a : ℝ} (ha : 0 < a) (y : Plane) (r : ℝ) (hr : 0 ≤ r) : HasDerivAt (f a y) (g a y r) r := by
    have h₁ := hw.direction h hV a y (hup ha hr (y+r • y))
    have h₂ : HasDerivAt (fun r : ℝ => primitive w (a/2+r*a,y+r • y)) (along w a y (a/2+r*a,y+r • y)) r := by
      refine slide (h₁.congr_of_eventuallyEq (.of_forall fun s => ?_))
      dsimp only
      congr 2
      · ring
      · module
    have h₃ := (hasDerivAt_const r (primitive w (a/2,0))).inner ℂ h₂
    rw [inner_zero_left,add_zero] at h₃
    have hp := hO.pair (hw.along_orbit a y) h hV (p := (a/2,0)) (q := (a/2+r*a,y+r • y))
      (p' := (a/2+r*a,-(r • y))) (q' := (a/2,y)) (half_pos ha) (hup ha hr _) (hup ha hr _)
      (half_pos ha) (by dsimp only; ring) (by dsimp only; module)
    rwa [hp] at h₃
  have hg {a : ℝ} (ha : 0 < a) (y : Plane) (r : ℝ) (hr : 0 ≤ r) : HasDerivAt (g a y) (k a y r) r := by
    have h₁ := hw.direction h hV a (-y) (hup ha hr (-(r • y)))
    have h₂ : HasDerivAt (fun r : ℝ => primitive w (a/2+r*a,-(r • y))) (along w a (-y) (a/2+r*a,-(r • y))) r := by
      refine slide (h₁.congr_of_eventuallyEq (.of_forall fun s => ?_))
      dsimp only
      congr 2
      · ring
      · module
    have h₃ := h₂.inner ℂ (hasDerivAt_const r (along w a y (a/2,y)))
    rwa [inner_zero_right,zero_add] at h₃
  have hv {a : ℝ} (ha : 0 < a) (y : Plane) : Tendsto (f a y) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun r : ℝ => primitive w (a/2+r*a,0)) atTop (𝓝 0) :=
      (hw.primitive_vanish h hV).comp (tendsto_atTop_add_const_left atTop (a/2)
        (tendsto_id.atTop_mul_const ha))
    have h₂ := h₁.norm.const_mul ‖primitive w (a/2,0)‖
    rw [norm_zero,mul_zero] at h₂
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [hO.norm_shift h hV (hup ha hr _)]
  have hz := affine (f := fun r => f a y r - f b z r) (g := fun r => g a y r - g b z r)
    (fun r hr => (hf ha y r hr).sub (hf hb z r hr)) (fun r hr => by
      have hh := (hg ha y r hr).sub (hg hb z r hr)
      have hk : k a y r = k b z r := by
        change ⟪_,_⟫_ℂ = ⟪_,_⟫_ℂ
        rw [ray_scale hw h hV ha y hr,ray_scale hw h hV hb z hr,hs ((1+r)*a) ((1+r)*b) ((1+r) • y)
          ((1+r) • z) (by positivity) (by positivity) (by
            rw [norm_smul,norm_smul,mul_pow,mul_pow,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,← mul_add,
              ← mul_add,he])]
      rwa [hk,sub_self] at hh) (by simpa using (hv ha y).sub (hv hb z))
  simpa [f,sub_eq_zero] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end

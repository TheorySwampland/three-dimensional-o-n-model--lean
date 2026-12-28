module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Ray.Word
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport along a fixed product of radial coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray

open Filter Tier Grading
open scoped ContDiff InnerProductSpace Topology Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Action E}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : E →ₗᵢ[ℝ] H} {u : ℝ → E} {b r t : ℝ} {X : Module.End ℝ E}

/-- Only differentiability after embedding in the reflection space is
required. The charge operators themselves are algebraic. -/
structure Orbit (R : Action E) (ι : E →ₗᵢ[ℝ] H) (b : ℝ) (u : ℝ → E) : Prop where
  smooth : ∀ X, Word R X → ∀ r ∈ Set.Ioo (0:ℝ) 1,
    DifferentiableAt ℝ (fun t => ι (X (u t))) r
  radial : ∀ y : E, ∀ r ∈ Set.Ioo (0:ℝ) 1,
    HasDerivAt (fun t => ⟪u t,y⟫_ℝ) ((⟪u r,R.D y⟫_ℝ - b*⟪u r,y⟫_ℝ) / r) r

private theorem joint {f g : ℝ → H} {a b : ℝ}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (ha : HasDerivAt (fun t => ⟪f t,g r⟫_ℝ) a r)
    (hb : HasDerivAt (fun t => ⟪f r,g t⟫_ℝ) b r) :
    HasDerivAt (fun t => ⟪f t,g t⟫_ℝ) (b+a) r := by
  have h₁ := hf.hasDerivAt.inner ℝ (hasDerivAt_const r (g r))
  have h₂ := (hasDerivAt_const r (f r)).inner ℝ hg.hasDerivAt
  rw [inner_zero_right,zero_add] at h₁
  rw [inner_zero_left,add_zero] at h₂
  rw [ha.unique h₁,hb.unique h₂]
  exact hf.hasDerivAt.inner ℝ hg.hasDerivAt

theorem Orbit.product (h : Orbit R ι b u) (hr : R.Law) (hb : R.Radial (Jet.pairing E))
    (hw : Word R X) (ht : 0 < t) (hs : r ∈ Set.Ioo t 1) :
    HasDerivAt (fun s : ℝ => ⟪X (u s),X (u (t/s))⟫_ℝ) 0 r := by
  obtain ⟨Y,_,hy,hd⟩ := hw.neutral hr hb
  have hy' (x y : E) : ⟪x,Y y⟫_ℝ = ⟪y,Y x⟫_ℝ := by rw [← hy,← hy,real_inner_comm]
  have hd' (x y : E) : ⟪x,R.D (Y y)⟫_ℝ = ⟪y,R.D (Y x)⟫_ℝ := by
    have he : ⟪R.D y,Y x⟫_ℝ = ⟪y,R.D (Y x)⟫_ℝ := hb.symmetric hr y (Y x)
    rw [hd,hy',he]
  have hr' := ht.trans hs.1
  have hq : t/r ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos ht hr',(div_lt_one hr').mpr hs.1⟩
  have ht' : HasDerivAt (fun s : ℝ => t/s) (-t/r^2) r := by
    simpa using! (hasDerivAt_const r t).div (hasDerivAt_id' r) hr'.ne'
  let f := fun s => ι (X (u s))
  have h₁ : HasDerivAt (fun s => ⟪f s,f (t/r)⟫_ℝ)
      ((⟪u r,R.D (Y (u (t/r)))⟫_ℝ - b*⟪u r,Y (u (t/r))⟫_ℝ) / r) r := by
    simp only [f,LinearIsometry.inner_map_map,hy]
    exact h.radial _ _ ⟨hr',hs.2⟩
  have h₂ : HasDerivAt (fun s => ⟪f r,f s⟫_ℝ)
      ((⟪u (t/r),R.D (Y (u r))⟫_ℝ - b*⟪u (t/r),Y (u r)⟫_ℝ) / (t/r)) (t/r) := by
    simp only [f,LinearIsometry.inner_map_map,hy,hy' (u r)]
    exact h.radial _ _ hq
  have hh := joint (f := f) (g := fun s => f (t/s))
    (h.smooth _ hw _ ⟨hr',hs.2⟩) ((h.smooth _ hw _ hq).comp r ht'.differentiableAt)
    h₁ (h₂.comp r ht')
  simp only [f,LinearIsometry.inner_map_map] at hh
  refine hh.congr_deriv ?_
  rw [hd' (u r),hy' (u r)]
  field_simp
  ring


theorem Orbit.transport (h : Orbit R ι b u) (hr : R.Law) (hb : R.Radial (Jet.pairing E))
    (hw : Word R X) (h₁ : r ∈ Set.Ioo (0:ℝ) (1/2)) (h₂ : t ∈ Set.Ioo (0:ℝ) (1/2)) :
    ⟪X (u r),X (u t)⟫_ℝ = ⟪X (u (2*(r*t))),X (u (1/2))⟫_ℝ := by
  have hs := mul_pos h₁.1 h₂.1
  have hrt : r*t < r := mul_lt_of_lt_one_right h₁.1 (by linarith [h₂.2])
  have ha : r ∈ Set.Ioo (r*t) 1 := ⟨hrt,by linarith [h₁.2]⟩
  have hd : 2*(r*t) ∈ Set.Ioo (r*t) 1 := ⟨by linarith,by linarith [h₁.2]⟩
  let g := fun s : ℝ => ⟪X (u s),X (u (r*t/s))⟫_ℝ
  have he : g r = g (2*(r*t)) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hw' => (h.product hr hb hw hs hw').differentiableAt.differentiableWithinAt)
      (fun {_} hw' => (h.product hr hb hw hs hw').deriv) ha hd
  rwa [show g r = ⟪X (u r),X (u t)⟫_ℝ by dsimp [g]; rw [mul_div_cancel_left₀ _ h₁.1.ne'],
    show g (2*(r*t)) = ⟪X (u (2*(r*t))),X (u (1/2))⟫_ℝ by
      dsimp [g]; rw [show r*t / (2*(r*t)) = 1/2 by field_simp; exact div_self hs.ne']] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Ray
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A reflection identity upgrades nonuniform power bounds to an
estimate using only the norm at unit radius. No uniformity in the
number of insertions or the shapes of their supports is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Real
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : ℝ → H} {q r : ℝ}

def Mild (x : ℝ → H) (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s ∈ Ioc (0:ℝ) 1, ‖x s‖ ≤ C * s^q

def Reflects (x y : ℝ → H) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) 1, ⟪x s,y s⟫_ℂ = ⟪x 1,y (s*s)⟫_ℂ

omit [InnerProductSpace ℂ H] in
theorem Mild.add (hx : Mild x q) (hy : Mild y q) : Mild (x+y) q := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := hy
  refine ⟨C+D,fun s hs => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hC s hs) (hD s hs))

theorem Mild.smul (hx : Mild x q) (a : ℂ) : Mild (a • x) q := by
  obtain ⟨C,hC⟩ := hx
  refine ⟨‖a‖*C,fun s hs => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)

private theorem control (f : ℝ → ℝ)
    (hb : ∃ C, ∀ s ∈ Ioc (0:ℝ) 1, f s ≤ C)
    (hs : ∀ s ∈ Ioc (0:ℝ) 1, 2*f s ≤ f 1 + f (s*s))
    (hr : r ∈ Ioc (0:ℝ) 1) : f r ≤ f 1 := by
  obtain ⟨C,hC⟩ := hb
  let S := f '' Ioc 0 1
  have hd : BddAbove S := by
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hC t ht
  have hm (t) (ht : t ∈ Ioc (0:ℝ) 1) : f t ≤ sSup S := le_csSup hd ⟨_,ht,rfl⟩
  have he : sSup S ≤ (f 1 + sSup S)/2 := by
    refine csSup_le ⟨_,r,hr,rfl⟩ ?_
    rintro _ ⟨s,hu,rfl⟩
    have hv := hm (s*s) ⟨mul_pos hu.1 hu.1,(mul_le_of_le_one_right hu.1.le hu.2).trans hu.2⟩
    linarith only [hs s hu,hv]
  linarith only [hm r hr,he]

theorem Mild.bound (hx : Mild x q) (he : Reflects x x) (hr : r ∈ Ioc (0:ℝ) 1) :
    ‖x r‖ ≤ ‖x 1‖ * r^q := by
  let f := fun s : ℝ => ‖x s‖ / s^q
  obtain ⟨C,hC⟩ := hx
  have hb : ∃ C, ∀ s ∈ Ioc (0:ℝ) 1, f s ≤ C :=
    ⟨C,fun s hs => (div_le_iff₀ (rpow_pos_of_pos hs.1 q)).mpr (hC s hs)⟩
  have hs (s : ℝ) (ht : s ∈ Ioc (0:ℝ) 1) : 2*f s ≤ f 1 + f (s*s) := by
    have hu := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (x 1) (x (s*s)))
    rw [← he s ht,show (⟪x s,x s⟫_ℂ).re = ‖x s‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
      abs_of_nonneg (sq_nonneg _)] at hu
    have hv : f s ^ 2 ≤ f 1 * f (s*s) := by
      simp only [f,one_rpow,div_one,Real.mul_rpow ht.1.le ht.1.le,div_pow,← mul_div_assoc]
      rw [← sq (s^q)]
      exact div_le_div_of_nonneg_right hu (sq_nonneg _)
    have ha : 0 ≤ f 1 + f (s*s) := by
      have ht' := ht.1
      unfold f
      positivity
    exact le_of_sq_le_sq (by linarith only [hv,sq_nonneg (f 1-f (s*s))]) ha
  apply (div_le_iff₀ (rpow_pos_of_pos hr.1 q)).mp
  simpa only [f,one_rpow,div_one] using control f hb hs hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
